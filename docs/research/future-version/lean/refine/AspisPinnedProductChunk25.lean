import AspisPinnedProductChunk24
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1
def ProductNode1875 : WideExact := ProductNode1870 ^ 1
theorem ProductNode1875Value : ProductNode1875 = (word 2093854692 0 0 0 0 0 0 0) := by
  unfold ProductNode1875
  have hp := ProductNode1874Value
  change (ProductNode1870) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1870Value] at hp
  rw [ProductNode1870Value]
  exact product_power (word 2093854692 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 2093854692 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2093854692 0 0 0 0 0 0 0 2093854692 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1875Value
def ProductNode1876 : WideExact := ProductNode1870 ^ 2
theorem ProductNode1876Value : ProductNode1876 = (word 95507041 0 0 0 0 0 0 0) := by
  unfold ProductNode1876
  have hp := ProductNode1875Value
  change (ProductNode1870) ^ 1 = (word 2093854692 0 0 0 0 0 0 0) at hp
  rw [ProductNode1870Value] at hp
  rw [ProductNode1870Value]
  exact product_power (word 2093854692 0 0 0 0 0 0 0) (word 2093854692 0 0 0 0 0 0 0) (word 95507041 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2093854692 0 0 0 0 0 0 0 2093854692 0 0 0 0 0 0 0 95507041 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1876Value
def ProductNode1877 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1876
theorem ProductNode1877Value : ProductNode1877 = (word 191014082 0 0 0 0 0 0 0) := by
  unfold ProductNode1877
  rw [ProductNode1876Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 95507041 0 0 0 0 0 0 0 191014082 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1877Value
def ProductNode1878 : WideExact := ProductNode1877 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1878Value : ProductNode1878 = (word 191014081 0 0 0 0 0 0 0) := by
  unfold ProductNode1878
  rw [ProductNode1877Value]
  exact product_sub (word 191014082 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 191014081 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 191014081 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 191014082 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1878Value
def ProductNode1879 : WideExact := ProductNode1878 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1879Value : ProductNode1879 = (word 191014080 0 0 0 0 0 0 0) := by
  unfold ProductNode1879
  rw [ProductNode1878Value]
  exact product_sub (word 191014081 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 191014080 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 191014080 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 191014081 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1879Value
def ProductNode1880 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode1879
theorem ProductNode1880Value : ProductNode1880 = (word 302246360 859174370 103781115 1447151255 0 0 0 0) := by
  unfold ProductNode1880
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode1879Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 191014080 0 0 0 0 0 0 0 302246360 859174370 103781115 1447151255 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1880Value
def ProductNode1881 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1880
theorem ProductNode1881Value : ProductNode1881 = (word 302246361 859174370 103781115 1447151255 0 0 0 0) := by
  unfold ProductNode1881
  rw [ProductNode1880Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 302246360 859174370 103781115 1447151255 0 0 0 0 302246361 859174370 103781115 1447151255 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1881Value
def ProductNode1882 : WideExact := ProductNode1878 ^ 0
theorem ProductNode1882Value : ProductNode1882 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1882
  rw [ProductNode1878Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1882Value
def ProductNode1883 : WideExact := ProductNode1878 ^ 1
theorem ProductNode1883Value : ProductNode1883 = (word 191014081 0 0 0 0 0 0 0) := by
  unfold ProductNode1883
  have hp := ProductNode1882Value
  change (ProductNode1878) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1878Value] at hp
  rw [ProductNode1878Value]
  exact product_power (word 191014081 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 191014081 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 191014081 0 0 0 0 0 0 0 191014081 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1883Value
def ProductNode1884 : WideExact := ProductNode1878 ^ 2
theorem ProductNode1884Value : ProductNode1884 = (word 617552343 0 0 0 0 0 0 0) := by
  unfold ProductNode1884
  have hp := ProductNode1883Value
  change (ProductNode1878) ^ 1 = (word 191014081 0 0 0 0 0 0 0) at hp
  rw [ProductNode1878Value] at hp
  rw [ProductNode1878Value]
  exact product_power (word 191014081 0 0 0 0 0 0 0) (word 191014081 0 0 0 0 0 0 0) (word 617552343 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 191014081 0 0 0 0 0 0 0 191014081 0 0 0 0 0 0 0 617552343 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1884Value
def ProductNode1885 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1884
theorem ProductNode1885Value : ProductNode1885 = (word 1235104686 0 0 0 0 0 0 0) := by
  unfold ProductNode1885
  rw [ProductNode1884Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 617552343 0 0 0 0 0 0 0 1235104686 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1885Value
def ProductNode1886 : WideExact := ProductNode1885 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1886Value : ProductNode1886 = (word 1235104685 0 0 0 0 0 0 0) := by
  unfold ProductNode1886
  rw [ProductNode1885Value]
  exact product_sub (word 1235104686 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1235104685 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1235104685 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1235104686 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1886Value
def ProductNode1887 : WideExact := ProductNode1886 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1887Value : ProductNode1887 = (word 1235104684 0 0 0 0 0 0 0) := by
  unfold ProductNode1887
  rw [ProductNode1886Value]
  exact product_sub (word 1235104685 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1235104684 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1235104684 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1235104685 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1887Value
def ProductNode1888 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode1887
theorem ProductNode1888Value : ProductNode1888 = (word 1957209412 1431420514 2137624177 1352126316 0 0 0 0) := by
  unfold ProductNode1888
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode1887Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 1235104684 0 0 0 0 0 0 0 1957209412 1431420514 2137624177 1352126316 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1888Value
def ProductNode1889 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1888
theorem ProductNode1889Value : ProductNode1889 = (word 1957209413 1431420514 2137624177 1352126316 0 0 0 0) := by
  unfold ProductNode1889
  rw [ProductNode1888Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1957209412 1431420514 2137624177 1352126316 0 0 0 0 1957209413 1431420514 2137624177 1352126316 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1889Value
def ProductNode1890 : WideExact := ProductNode1886 ^ 0
theorem ProductNode1890Value : ProductNode1890 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1890
  rw [ProductNode1886Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1890Value
def ProductNode1891 : WideExact := ProductNode1886 ^ 1
theorem ProductNode1891Value : ProductNode1891 = (word 1235104685 0 0 0 0 0 0 0) := by
  unfold ProductNode1891
  have hp := ProductNode1890Value
  change (ProductNode1886) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1886Value] at hp
  rw [ProductNode1886Value]
  exact product_power (word 1235104685 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1235104685 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1235104685 0 0 0 0 0 0 0 1235104685 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1891Value
def ProductNode1892 : WideExact := ProductNode1886 ^ 2
theorem ProductNode1892Value : ProductNode1892 = (word 676436322 0 0 0 0 0 0 0) := by
  unfold ProductNode1892
  have hp := ProductNode1891Value
  change (ProductNode1886) ^ 1 = (word 1235104685 0 0 0 0 0 0 0) at hp
  rw [ProductNode1886Value] at hp
  rw [ProductNode1886Value]
  exact product_power (word 1235104685 0 0 0 0 0 0 0) (word 1235104685 0 0 0 0 0 0 0) (word 676436322 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1235104685 0 0 0 0 0 0 0 1235104685 0 0 0 0 0 0 0 676436322 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1892Value
def ProductNode1893 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1892
theorem ProductNode1893Value : ProductNode1893 = (word 1352872644 0 0 0 0 0 0 0) := by
  unfold ProductNode1893
  rw [ProductNode1892Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 676436322 0 0 0 0 0 0 0 1352872644 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1893Value
def ProductNode1894 : WideExact := ProductNode1893 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1894Value : ProductNode1894 = (word 1352872643 0 0 0 0 0 0 0) := by
  unfold ProductNode1894
  rw [ProductNode1893Value]
  exact product_sub (word 1352872644 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1352872643 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1352872643 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1352872644 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1894Value
def ProductNode1895 : WideExact := ProductNode1894 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1895Value : ProductNode1895 = (word 1352872642 0 0 0 0 0 0 0) := by
  unfold ProductNode1895
  rw [ProductNode1894Value]
  exact product_sub (word 1352872643 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1352872642 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1352872642 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1352872643 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1895Value
def ProductNode1896 : WideExact := (LiteralOpeningView.eK Final05Point) * ProductNode1895
theorem ProductNode1896Value : ProductNode1896 = (word 1082497439 1783044118 354606182 1217861042 0 0 0 0) := by
  unfold ProductNode1896
  rw [show (LiteralOpeningView.eK Final05Point) = (word 639854340 1505613629 721457992 715650501 0 0 0 0) from rfl]
  rw [ProductNode1895Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 1352872642 0 0 0 0 0 0 0 1082497439 1783044118 354606182 1217861042 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1896Value
def ProductNode1897 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1896
theorem ProductNode1897Value : ProductNode1897 = (word 1082497440 1783044118 354606182 1217861042 0 0 0 0) := by
  unfold ProductNode1897
  rw [ProductNode1896Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1082497439 1783044118 354606182 1217861042 0 0 0 0 1082497440 1783044118 354606182 1217861042 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1897Value
def ProductNode1898 : WideExact := ProductNode1894 ^ 0
theorem ProductNode1898Value : ProductNode1898 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1898
  rw [ProductNode1894Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1898Value
def ProductNode1899 : WideExact := ProductNode1894 ^ 1
theorem ProductNode1899Value : ProductNode1899 = (word 1352872643 0 0 0 0 0 0 0) := by
  unfold ProductNode1899
  have hp := ProductNode1898Value
  change (ProductNode1894) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1894Value] at hp
  rw [ProductNode1894Value]
  exact product_power (word 1352872643 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1352872643 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1352872643 0 0 0 0 0 0 0 1352872643 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1899Value
def ProductNode1900 : WideExact := ProductNode1894 ^ 2
theorem ProductNode1900Value : ProductNode1900 = (word 1093636112 0 0 0 0 0 0 0) := by
  unfold ProductNode1900
  have hp := ProductNode1899Value
  change (ProductNode1894) ^ 1 = (word 1352872643 0 0 0 0 0 0 0) at hp
  rw [ProductNode1894Value] at hp
  rw [ProductNode1894Value]
  exact product_power (word 1352872643 0 0 0 0 0 0 0) (word 1352872643 0 0 0 0 0 0 0) (word 1093636112 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1352872643 0 0 0 0 0 0 0 1352872643 0 0 0 0 0 0 0 1093636112 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1900Value
def ProductNode1901 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1900
theorem ProductNode1901Value : ProductNode1901 = (word 39788577 0 0 0 0 0 0 0) := by
  unfold ProductNode1901
  rw [ProductNode1900Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1093636112 0 0 0 0 0 0 0 39788577 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1901Value
def ProductNode1902 : WideExact := ProductNode1901 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1902Value : ProductNode1902 = (word 39788576 0 0 0 0 0 0 0) := by
  unfold ProductNode1902
  rw [ProductNode1901Value]
  exact product_sub (word 39788577 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 39788576 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 39788576 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 39788577 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1902Value
def ProductNode1903 : WideExact := ProductNode1897 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode1903Value : ProductNode1903 = (word 1082497440 1783044118 354606182 1217861042 0 0 0 0) := by
  unfold ProductNode1903
  rw [ProductNode1897Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode1903Value
def ProductNode1904 : WideExact := ProductNode1889 * ProductNode1903
theorem ProductNode1904Value : ProductNode1904 = (word 1050748711 1997777744 330195243 1259935090 0 0 0 0) := by
  unfold ProductNode1904
  rw [ProductNode1889Value,ProductNode1903Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1957209413 1431420514 2137624177 1352126316 0 0 0 0 1082497440 1783044118 354606182 1217861042 0 0 0 0 1050748711 1997777744 330195243 1259935090 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1904Value
def ProductNode1905 : WideExact := ProductNode1881 * ProductNode1904
theorem ProductNode1905Value : ProductNode1905 = (word 755268586 1755047765 1242763894 1631974620 0 0 0 0) := by
  unfold ProductNode1905
  rw [ProductNode1881Value,ProductNode1904Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 302246361 859174370 103781115 1447151255 0 0 0 0 1050748711 1997777744 330195243 1259935090 0 0 0 0 755268586 1755047765 1242763894 1631974620 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1905Value
def ProductNode1906 : WideExact := ProductNode1873 * ProductNode1905
theorem ProductNode1906Value : ProductNode1906 = (word 978714322 292620835 454492973 753254570 0 0 0 0) := by
  unfold ProductNode1906
  rw [ProductNode1873Value,ProductNode1905Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 888806563 467174002 305839031 610881127 0 0 0 0 755268586 1755047765 1242763894 1631974620 0 0 0 0 978714322 292620835 454492973 753254570 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1906Value
def ProductNode1907 : WideExact := ProductNode1865 * ProductNode1906
theorem ProductNode1907Value : ProductNode1907 = (word 2018725108 1032483539 411432628 720665940 0 0 0 0) := by
  unfold ProductNode1907
  rw [ProductNode1865Value,ProductNode1906Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1991151032 1482003449 1338062342 2016904068 0 0 0 0 978714322 292620835 454492973 753254570 0 0 0 0 2018725108 1032483539 411432628 720665940 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1907Value
def ProductNode1908 : WideExact := ProductNode1857 * ProductNode1907
theorem ProductNode1908Value : ProductNode1908 = (word 218034525 1673782734 1367221175 1404301711 0 0 0 0) := by
  unfold ProductNode1908
  rw [ProductNode1857Value,ProductNode1907Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1346043075 1185333709 1111328577 1912581135 0 0 0 0 2018725108 1032483539 411432628 720665940 0 0 0 0 218034525 1673782734 1367221175 1404301711 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1908Value
def ProductNode1909 : WideExact := (word 343411812 0 0 0 0 0 0 0) ^ 0
theorem ProductNode1909Value : ProductNode1909 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1909
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1909Value
def ProductNode1910 : WideExact := (word 343411812 0 0 0 0 0 0 0) ^ 1
theorem ProductNode1910Value : ProductNode1910 = (word 343411812 0 0 0 0 0 0 0) := by
  unfold ProductNode1910
  have hp := ProductNode1909Value
  change ((word 343411812 0 0 0 0 0 0 0)) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 343411812 0 0 0 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  exact product_power (word 343411812 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 343411812 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 343411812 0 0 0 0 0 0 0 343411812 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1910Value
def ProductNode1911 : WideExact := (word 343411812 0 0 0 0 0 0 0) ^ 2
theorem ProductNode1911Value : ProductNode1911 = (word 1100970886 0 0 0 0 0 0 0) := by
  unfold ProductNode1911
  have hp := ProductNode1910Value
  change ((word 343411812 0 0 0 0 0 0 0)) ^ 1 = (word 343411812 0 0 0 0 0 0 0) at hp
  change (word 343411812 0 0 0 0 0 0 0) ^ 1 = (word 343411812 0 0 0 0 0 0 0) at hp
  exact product_power (word 343411812 0 0 0 0 0 0 0) (word 343411812 0 0 0 0 0 0 0) (word 1100970886 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 343411812 0 0 0 0 0 0 0 343411812 0 0 0 0 0 0 0 1100970886 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1911Value
def ProductNode1912 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1911
theorem ProductNode1912Value : ProductNode1912 = (word 54458125 0 0 0 0 0 0 0) := by
  unfold ProductNode1912
  rw [ProductNode1911Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1100970886 0 0 0 0 0 0 0 54458125 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1912Value
def ProductNode1913 : WideExact := ProductNode1912 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1913Value : ProductNode1913 = (word 54458124 0 0 0 0 0 0 0) := by
  unfold ProductNode1913
  rw [ProductNode1912Value]
  exact product_sub (word 54458125 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 54458124 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 54458124 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 54458125 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1913Value
def ProductNode1914 : WideExact := ProductNode1913 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1914Value : ProductNode1914 = (word 54458123 0 0 0 0 0 0 0) := by
  unfold ProductNode1914
  rw [ProductNode1913Value]
  exact product_sub (word 54458124 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 54458123 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 54458123 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 54458124 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1914Value
def ProductNode1915 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode1914
theorem ProductNode1915Value : ProductNode1915 = (word 986315480 373787910 1419916745 761968759 0 0 0 0) := by
  unfold ProductNode1915
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode1914Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 54458123 0 0 0 0 0 0 0 986315480 373787910 1419916745 761968759 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1915Value
def ProductNode1916 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1915
theorem ProductNode1916Value : ProductNode1916 = (word 986315481 373787910 1419916745 761968759 0 0 0 0) := by
  unfold ProductNode1916
  rw [ProductNode1915Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 986315480 373787910 1419916745 761968759 0 0 0 0 986315481 373787910 1419916745 761968759 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1916Value
def ProductNode1917 : WideExact := ProductNode1913 ^ 0
theorem ProductNode1917Value : ProductNode1917 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1917
  rw [ProductNode1913Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1917Value
def ProductNode1918 : WideExact := ProductNode1913 ^ 1
theorem ProductNode1918Value : ProductNode1918 = (word 54458124 0 0 0 0 0 0 0) := by
  unfold ProductNode1918
  have hp := ProductNode1917Value
  change (ProductNode1913) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1913Value] at hp
  rw [ProductNode1913Value]
  exact product_power (word 54458124 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 54458124 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 54458124 0 0 0 0 0 0 0 54458124 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1918Value
def ProductNode1919 : WideExact := ProductNode1913 ^ 2
theorem ProductNode1919Value : ProductNode1919 = (word 1615674141 0 0 0 0 0 0 0) := by
  unfold ProductNode1919
  have hp := ProductNode1918Value
  change (ProductNode1913) ^ 1 = (word 54458124 0 0 0 0 0 0 0) at hp
  rw [ProductNode1913Value] at hp
  rw [ProductNode1913Value]
  exact product_power (word 54458124 0 0 0 0 0 0 0) (word 54458124 0 0 0 0 0 0 0) (word 1615674141 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 54458124 0 0 0 0 0 0 0 54458124 0 0 0 0 0 0 0 1615674141 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1919Value
def ProductNode1920 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1919
theorem ProductNode1920Value : ProductNode1920 = (word 1083864635 0 0 0 0 0 0 0) := by
  unfold ProductNode1920
  rw [ProductNode1919Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1615674141 0 0 0 0 0 0 0 1083864635 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1920Value
def ProductNode1921 : WideExact := ProductNode1920 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1921Value : ProductNode1921 = (word 1083864634 0 0 0 0 0 0 0) := by
  unfold ProductNode1921
  rw [ProductNode1920Value]
  exact product_sub (word 1083864635 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1083864634 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1083864634 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1083864635 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1921Value
def ProductNode1922 : WideExact := ProductNode1921 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1922Value : ProductNode1922 = (word 1083864633 0 0 0 0 0 0 0) := by
  unfold ProductNode1922
  rw [ProductNode1921Value]
  exact product_sub (word 1083864634 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1083864633 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1083864633 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1083864634 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1922Value
def ProductNode1923 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode1922
theorem ProductNode1923Value : ProductNode1923 = (word 1160683295 211172526 274200675 1453329107 0 0 0 0) := by
  unfold ProductNode1923
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode1922Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 1083864633 0 0 0 0 0 0 0 1160683295 211172526 274200675 1453329107 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1923Value
def ProductNode1924 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1923
theorem ProductNode1924Value : ProductNode1924 = (word 1160683296 211172526 274200675 1453329107 0 0 0 0) := by
  unfold ProductNode1924
  rw [ProductNode1923Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1160683295 211172526 274200675 1453329107 0 0 0 0 1160683296 211172526 274200675 1453329107 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1924Value
def ProductNode1925 : WideExact := ProductNode1921 ^ 0
theorem ProductNode1925Value : ProductNode1925 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1925
  rw [ProductNode1921Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1925Value
def ProductNode1926 : WideExact := ProductNode1921 ^ 1
theorem ProductNode1926Value : ProductNode1926 = (word 1083864634 0 0 0 0 0 0 0) := by
  unfold ProductNode1926
  have hp := ProductNode1925Value
  change (ProductNode1921) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1921Value] at hp
  rw [ProductNode1921Value]
  exact product_power (word 1083864634 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1083864634 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1083864634 0 0 0 0 0 0 0 1083864634 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1926Value
def ProductNode1927 : WideExact := ProductNode1921 ^ 2
theorem ProductNode1927Value : ProductNode1927 = (word 352105923 0 0 0 0 0 0 0) := by
  unfold ProductNode1927
  have hp := ProductNode1926Value
  change (ProductNode1921) ^ 1 = (word 1083864634 0 0 0 0 0 0 0) at hp
  rw [ProductNode1921Value] at hp
  rw [ProductNode1921Value]
  exact product_power (word 1083864634 0 0 0 0 0 0 0) (word 1083864634 0 0 0 0 0 0 0) (word 352105923 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1083864634 0 0 0 0 0 0 0 1083864634 0 0 0 0 0 0 0 352105923 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1927Value
def ProductNode1928 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1927
theorem ProductNode1928Value : ProductNode1928 = (word 704211846 0 0 0 0 0 0 0) := by
  unfold ProductNode1928
  rw [ProductNode1927Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 352105923 0 0 0 0 0 0 0 704211846 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1928Value
def ProductNode1929 : WideExact := ProductNode1928 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1929Value : ProductNode1929 = (word 704211845 0 0 0 0 0 0 0) := by
  unfold ProductNode1929
  rw [ProductNode1928Value]
  exact product_sub (word 704211846 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 704211845 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 704211845 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 704211846 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1929Value
def ProductNode1930 : WideExact := ProductNode1929 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1930Value : ProductNode1930 = (word 704211844 0 0 0 0 0 0 0) := by
  unfold ProductNode1930
  rw [ProductNode1929Value]
  exact product_sub (word 704211845 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 704211844 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 704211844 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 704211845 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1930Value
def ProductNode1931 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode1930
theorem ProductNode1931Value : ProductNode1931 = (word 1831691153 1348559088 832481225 1162757447 0 0 0 0) := by
  unfold ProductNode1931
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode1930Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 704211844 0 0 0 0 0 0 0 1831691153 1348559088 832481225 1162757447 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1931Value
def ProductNode1932 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1931
theorem ProductNode1932Value : ProductNode1932 = (word 1831691154 1348559088 832481225 1162757447 0 0 0 0) := by
  unfold ProductNode1932
  rw [ProductNode1931Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1831691153 1348559088 832481225 1162757447 0 0 0 0 1831691154 1348559088 832481225 1162757447 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1932Value
def ProductNode1933 : WideExact := ProductNode1929 ^ 0
theorem ProductNode1933Value : ProductNode1933 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1933
  rw [ProductNode1929Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1933Value
def ProductNode1934 : WideExact := ProductNode1929 ^ 1
theorem ProductNode1934Value : ProductNode1934 = (word 704211845 0 0 0 0 0 0 0) := by
  unfold ProductNode1934
  have hp := ProductNode1933Value
  change (ProductNode1929) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1929Value] at hp
  rw [ProductNode1929Value]
  exact product_power (word 704211845 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 704211845 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 704211845 0 0 0 0 0 0 0 704211845 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1934Value
def ProductNode1935 : WideExact := ProductNode1929 ^ 2
theorem ProductNode1935Value : ProductNode1935 = (word 2108039678 0 0 0 0 0 0 0) := by
  unfold ProductNode1935
  have hp := ProductNode1934Value
  change (ProductNode1929) ^ 1 = (word 704211845 0 0 0 0 0 0 0) at hp
  rw [ProductNode1929Value] at hp
  rw [ProductNode1929Value]
  exact product_power (word 704211845 0 0 0 0 0 0 0) (word 704211845 0 0 0 0 0 0 0) (word 2108039678 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 704211845 0 0 0 0 0 0 0 704211845 0 0 0 0 0 0 0 2108039678 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1935Value
def ProductNode1936 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1935
theorem ProductNode1936Value : ProductNode1936 = (word 2068595709 0 0 0 0 0 0 0) := by
  unfold ProductNode1936
  rw [ProductNode1935Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 2108039678 0 0 0 0 0 0 0 2068595709 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1936Value
def ProductNode1937 : WideExact := ProductNode1936 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1937Value : ProductNode1937 = (word 2068595708 0 0 0 0 0 0 0) := by
  unfold ProductNode1937
  rw [ProductNode1936Value]
  exact product_sub (word 2068595709 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 2068595708 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 2068595708 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2068595709 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1937Value
def ProductNode1938 : WideExact := ProductNode1937 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1938Value : ProductNode1938 = (word 2068595707 0 0 0 0 0 0 0) := by
  unfold ProductNode1938
  rw [ProductNode1937Value]
  exact product_sub (word 2068595708 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 2068595707 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 2068595707 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2068595708 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1938Value
def ProductNode1939 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode1938
theorem ProductNode1939Value : ProductNode1939 = (word 67010963 686448629 202068201 201105139 0 0 0 0) := by
  unfold ProductNode1939
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode1938Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 2068595707 0 0 0 0 0 0 0 67010963 686448629 202068201 201105139 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1939Value
def ProductNode1940 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1939
theorem ProductNode1940Value : ProductNode1940 = (word 67010964 686448629 202068201 201105139 0 0 0 0) := by
  unfold ProductNode1940
  rw [ProductNode1939Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 67010963 686448629 202068201 201105139 0 0 0 0 67010964 686448629 202068201 201105139 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1940Value
def ProductNode1941 : WideExact := ProductNode1937 ^ 0
theorem ProductNode1941Value : ProductNode1941 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1941
  rw [ProductNode1937Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1941Value
def ProductNode1942 : WideExact := ProductNode1937 ^ 1
theorem ProductNode1942Value : ProductNode1942 = (word 2068595708 0 0 0 0 0 0 0) := by
  unfold ProductNode1942
  have hp := ProductNode1941Value
  change (ProductNode1937) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1937Value] at hp
  rw [ProductNode1937Value]
  exact product_power (word 2068595708 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 2068595708 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2068595708 0 0 0 0 0 0 0 2068595708 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1942Value
def ProductNode1943 : WideExact := ProductNode1937 ^ 2
theorem ProductNode1943Value : ProductNode1943 = (word 242393130 0 0 0 0 0 0 0) := by
  unfold ProductNode1943
  have hp := ProductNode1942Value
  change (ProductNode1937) ^ 1 = (word 2068595708 0 0 0 0 0 0 0) at hp
  rw [ProductNode1937Value] at hp
  rw [ProductNode1937Value]
  exact product_power (word 2068595708 0 0 0 0 0 0 0) (word 2068595708 0 0 0 0 0 0 0) (word 242393130 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2068595708 0 0 0 0 0 0 0 2068595708 0 0 0 0 0 0 0 242393130 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1943Value
def ProductNode1944 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1943
theorem ProductNode1944Value : ProductNode1944 = (word 484786260 0 0 0 0 0 0 0) := by
  unfold ProductNode1944
  rw [ProductNode1943Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 242393130 0 0 0 0 0 0 0 484786260 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1944Value
def ProductNode1945 : WideExact := ProductNode1944 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1945Value : ProductNode1945 = (word 484786259 0 0 0 0 0 0 0) := by
  unfold ProductNode1945
  rw [ProductNode1944Value]
  exact product_sub (word 484786260 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 484786259 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 484786259 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 484786260 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1945Value
def ProductNode1946 : WideExact := ProductNode1945 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1946Value : ProductNode1946 = (word 484786258 0 0 0 0 0 0 0) := by
  unfold ProductNode1946
  rw [ProductNode1945Value]
  exact product_sub (word 484786259 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 484786258 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 484786258 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 484786259 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1946Value
def ProductNode1947 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode1946
theorem ProductNode1947Value : ProductNode1947 = (word 451926752 1989301752 2121462667 282699970 0 0 0 0) := by
  unfold ProductNode1947
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode1946Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 484786258 0 0 0 0 0 0 0 451926752 1989301752 2121462667 282699970 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1947Value
def ProductNode1948 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1947
theorem ProductNode1948Value : ProductNode1948 = (word 451926753 1989301752 2121462667 282699970 0 0 0 0) := by
  unfold ProductNode1948
  rw [ProductNode1947Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 451926752 1989301752 2121462667 282699970 0 0 0 0 451926753 1989301752 2121462667 282699970 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1948Value
def ProductNode1949 : WideExact := ProductNode1945 ^ 0
theorem ProductNode1949Value : ProductNode1949 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1949
  rw [ProductNode1945Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1949Value
end AspisRefine.PinnedArithmetic
