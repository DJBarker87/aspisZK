import AspisPinnedProductChunk26
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1
def ProductNode2025 : WideExact := ProductNode1983 * ProductNode2024
theorem ProductNode2025Value : ProductNode2025 = (word 1699059394 607264177 2049666693 434862602 0 0 0 0) := by
  unfold ProductNode2025
  rw [ProductNode1983Value,ProductNode2024Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1852398678 1593471161 1632704319 25138863 0 0 0 0 1667093209 193010121 1084668961 1202407455 0 0 0 0 1699059394 607264177 2049666693 434862602 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2025Value
def ProductNode2026 : WideExact := ProductNode1975 * ProductNode2025
theorem ProductNode2026Value : ProductNode2026 = (word 1743297073 1687167430 1700138491 1813739105 0 0 0 0) := by
  unfold ProductNode2026
  rw [ProductNode1975Value,ProductNode2025Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2123999247 1126122726 904854374 495855221 0 0 0 0 1699059394 607264177 2049666693 434862602 0 0 0 0 1743297073 1687167430 1700138491 1813739105 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2026Value
def ProductNode2027 : WideExact := (word 1704229874 0 0 0 0 0 0 0) ^ 0
theorem ProductNode2027Value : ProductNode2027 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2027
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2027Value
def ProductNode2028 : WideExact := (word 1704229874 0 0 0 0 0 0 0) ^ 1
theorem ProductNode2028Value : ProductNode2028 = (word 1704229874 0 0 0 0 0 0 0) := by
  unfold ProductNode2028
  have hp := ProductNode2027Value
  change ((word 1704229874 0 0 0 0 0 0 0)) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 1704229874 0 0 0 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  exact product_power (word 1704229874 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1704229874 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1704229874 0 0 0 0 0 0 0 1704229874 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2028Value
def ProductNode2029 : WideExact := (word 1704229874 0 0 0 0 0 0 0) ^ 2
theorem ProductNode2029Value : ProductNode2029 = (word 1349480605 0 0 0 0 0 0 0) := by
  unfold ProductNode2029
  have hp := ProductNode2028Value
  change ((word 1704229874 0 0 0 0 0 0 0)) ^ 1 = (word 1704229874 0 0 0 0 0 0 0) at hp
  change (word 1704229874 0 0 0 0 0 0 0) ^ 1 = (word 1704229874 0 0 0 0 0 0 0) at hp
  exact product_power (word 1704229874 0 0 0 0 0 0 0) (word 1704229874 0 0 0 0 0 0 0) (word 1349480605 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1704229874 0 0 0 0 0 0 0 1704229874 0 0 0 0 0 0 0 1349480605 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2029Value
def ProductNode2030 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2029
theorem ProductNode2030Value : ProductNode2030 = (word 551477563 0 0 0 0 0 0 0) := by
  unfold ProductNode2030
  rw [ProductNode2029Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1349480605 0 0 0 0 0 0 0 551477563 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2030Value
def ProductNode2031 : WideExact := ProductNode2030 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2031Value : ProductNode2031 = (word 551477562 0 0 0 0 0 0 0) := by
  unfold ProductNode2031
  rw [ProductNode2030Value]
  exact product_sub (word 551477563 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 551477562 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 551477562 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 551477563 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2031Value
def ProductNode2032 : WideExact := ProductNode2031 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2032Value : ProductNode2032 = (word 551477561 0 0 0 0 0 0 0) := by
  unfold ProductNode2032
  rw [ProductNode2031Value]
  exact product_sub (word 551477562 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 551477561 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 551477561 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 551477562 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2032Value
def ProductNode2033 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode2032
theorem ProductNode2033Value : ProductNode2033 = (word 1991107118 1381335030 825437548 194573322 0 0 0 0) := by
  unfold ProductNode2033
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode2032Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 551477561 0 0 0 0 0 0 0 1991107118 1381335030 825437548 194573322 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2033Value
def ProductNode2034 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2033
theorem ProductNode2034Value : ProductNode2034 = (word 1991107119 1381335030 825437548 194573322 0 0 0 0) := by
  unfold ProductNode2034
  rw [ProductNode2033Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1991107118 1381335030 825437548 194573322 0 0 0 0 1991107119 1381335030 825437548 194573322 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2034Value
def ProductNode2035 : WideExact := ProductNode2031 ^ 0
theorem ProductNode2035Value : ProductNode2035 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2035
  rw [ProductNode2031Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2035Value
def ProductNode2036 : WideExact := ProductNode2031 ^ 1
theorem ProductNode2036Value : ProductNode2036 = (word 551477562 0 0 0 0 0 0 0) := by
  unfold ProductNode2036
  have hp := ProductNode2035Value
  change (ProductNode2031) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2031Value] at hp
  rw [ProductNode2031Value]
  exact product_power (word 551477562 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 551477562 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 551477562 0 0 0 0 0 0 0 551477562 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2036Value
def ProductNode2037 : WideExact := ProductNode2031 ^ 2
theorem ProductNode2037Value : ProductNode2037 = (word 1865414103 0 0 0 0 0 0 0) := by
  unfold ProductNode2037
  have hp := ProductNode2036Value
  change (ProductNode2031) ^ 1 = (word 551477562 0 0 0 0 0 0 0) at hp
  rw [ProductNode2031Value] at hp
  rw [ProductNode2031Value]
  exact product_power (word 551477562 0 0 0 0 0 0 0) (word 551477562 0 0 0 0 0 0 0) (word 1865414103 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 551477562 0 0 0 0 0 0 0 551477562 0 0 0 0 0 0 0 1865414103 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2037Value
def ProductNode2038 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2037
theorem ProductNode2038Value : ProductNode2038 = (word 1583344559 0 0 0 0 0 0 0) := by
  unfold ProductNode2038
  rw [ProductNode2037Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1865414103 0 0 0 0 0 0 0 1583344559 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2038Value
def ProductNode2039 : WideExact := ProductNode2038 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2039Value : ProductNode2039 = (word 1583344558 0 0 0 0 0 0 0) := by
  unfold ProductNode2039
  rw [ProductNode2038Value]
  exact product_sub (word 1583344559 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1583344558 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1583344558 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1583344559 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2039Value
def ProductNode2040 : WideExact := ProductNode2039 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2040Value : ProductNode2040 = (word 1583344557 0 0 0 0 0 0 0) := by
  unfold ProductNode2040
  rw [ProductNode2039Value]
  exact product_sub (word 1583344558 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1583344557 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1583344557 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1583344558 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2040Value
def ProductNode2041 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode2040
theorem ProductNode2041Value : ProductNode2041 = (word 1421681370 713554641 1292981478 1924744775 0 0 0 0) := by
  unfold ProductNode2041
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode2040Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 1583344557 0 0 0 0 0 0 0 1421681370 713554641 1292981478 1924744775 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2041Value
def ProductNode2042 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2041
theorem ProductNode2042Value : ProductNode2042 = (word 1421681371 713554641 1292981478 1924744775 0 0 0 0) := by
  unfold ProductNode2042
  rw [ProductNode2041Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1421681370 713554641 1292981478 1924744775 0 0 0 0 1421681371 713554641 1292981478 1924744775 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2042Value
def ProductNode2043 : WideExact := ProductNode2039 ^ 0
theorem ProductNode2043Value : ProductNode2043 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2043
  rw [ProductNode2039Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2043Value
def ProductNode2044 : WideExact := ProductNode2039 ^ 1
theorem ProductNode2044Value : ProductNode2044 = (word 1583344558 0 0 0 0 0 0 0) := by
  unfold ProductNode2044
  have hp := ProductNode2043Value
  change (ProductNode2039) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2039Value] at hp
  rw [ProductNode2039Value]
  exact product_power (word 1583344558 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1583344558 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1583344558 0 0 0 0 0 0 0 1583344558 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2044Value
def ProductNode2045 : WideExact := ProductNode2039 ^ 2
theorem ProductNode2045Value : ProductNode2045 = (word 1370625101 0 0 0 0 0 0 0) := by
  unfold ProductNode2045
  have hp := ProductNode2044Value
  change (ProductNode2039) ^ 1 = (word 1583344558 0 0 0 0 0 0 0) at hp
  rw [ProductNode2039Value] at hp
  rw [ProductNode2039Value]
  exact product_power (word 1583344558 0 0 0 0 0 0 0) (word 1583344558 0 0 0 0 0 0 0) (word 1370625101 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1583344558 0 0 0 0 0 0 0 1583344558 0 0 0 0 0 0 0 1370625101 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2045Value
def ProductNode2046 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2045
theorem ProductNode2046Value : ProductNode2046 = (word 593766555 0 0 0 0 0 0 0) := by
  unfold ProductNode2046
  rw [ProductNode2045Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1370625101 0 0 0 0 0 0 0 593766555 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2046Value
def ProductNode2047 : WideExact := ProductNode2046 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2047Value : ProductNode2047 = (word 593766554 0 0 0 0 0 0 0) := by
  unfold ProductNode2047
  rw [ProductNode2046Value]
  exact product_sub (word 593766555 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 593766554 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 593766554 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 593766555 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2047Value
def ProductNode2048 : WideExact := ProductNode2047 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2048Value : ProductNode2048 = (word 593766553 0 0 0 0 0 0 0) := by
  unfold ProductNode2048
  rw [ProductNode2047Value]
  exact product_sub (word 593766554 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 593766553 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 593766553 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 593766554 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2048Value
def ProductNode2049 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode2048
theorem ProductNode2049Value : ProductNode2049 = (word 629136371 719933498 1279437046 1928724326 0 0 0 0) := by
  unfold ProductNode2049
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode2048Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 593766553 0 0 0 0 0 0 0 629136371 719933498 1279437046 1928724326 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2049Value
def ProductNode2050 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2049
theorem ProductNode2050Value : ProductNode2050 = (word 629136372 719933498 1279437046 1928724326 0 0 0 0) := by
  unfold ProductNode2050
  rw [ProductNode2049Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 629136371 719933498 1279437046 1928724326 0 0 0 0 629136372 719933498 1279437046 1928724326 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2050Value
def ProductNode2051 : WideExact := ProductNode2047 ^ 0
theorem ProductNode2051Value : ProductNode2051 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2051
  rw [ProductNode2047Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2051Value
def ProductNode2052 : WideExact := ProductNode2047 ^ 1
theorem ProductNode2052Value : ProductNode2052 = (word 593766554 0 0 0 0 0 0 0) := by
  unfold ProductNode2052
  have hp := ProductNode2051Value
  change (ProductNode2047) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2047Value] at hp
  rw [ProductNode2047Value]
  exact product_power (word 593766554 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 593766554 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 593766554 0 0 0 0 0 0 0 593766554 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2052Value
def ProductNode2053 : WideExact := ProductNode2047 ^ 2
theorem ProductNode2053Value : ProductNode2053 = (word 1686737207 0 0 0 0 0 0 0) := by
  unfold ProductNode2053
  have hp := ProductNode2052Value
  change (ProductNode2047) ^ 1 = (word 593766554 0 0 0 0 0 0 0) at hp
  rw [ProductNode2047Value] at hp
  rw [ProductNode2047Value]
  exact product_power (word 593766554 0 0 0 0 0 0 0) (word 593766554 0 0 0 0 0 0 0) (word 1686737207 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 593766554 0 0 0 0 0 0 0 593766554 0 0 0 0 0 0 0 1686737207 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2053Value
def ProductNode2054 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2053
theorem ProductNode2054Value : ProductNode2054 = (word 1225990767 0 0 0 0 0 0 0) := by
  unfold ProductNode2054
  rw [ProductNode2053Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1686737207 0 0 0 0 0 0 0 1225990767 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2054Value
def ProductNode2055 : WideExact := ProductNode2054 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2055Value : ProductNode2055 = (word 1225990766 0 0 0 0 0 0 0) := by
  unfold ProductNode2055
  rw [ProductNode2054Value]
  exact product_sub (word 1225990767 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1225990766 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1225990766 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1225990767 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2055Value
def ProductNode2056 : WideExact := ProductNode2055 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2056Value : ProductNode2056 = (word 1225990765 0 0 0 0 0 0 0) := by
  unfold ProductNode2056
  rw [ProductNode2055Value]
  exact product_sub (word 1225990766 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1225990765 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1225990765 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1225990766 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2056Value
def ProductNode2057 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode2056
theorem ProductNode2057Value : ProductNode2057 = (word 824916174 784060186 397324488 604065915 0 0 0 0) := by
  unfold ProductNode2057
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode2056Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 1225990765 0 0 0 0 0 0 0 824916174 784060186 397324488 604065915 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2057Value
def ProductNode2058 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2057
theorem ProductNode2058Value : ProductNode2058 = (word 824916175 784060186 397324488 604065915 0 0 0 0) := by
  unfold ProductNode2058
  rw [ProductNode2057Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 824916174 784060186 397324488 604065915 0 0 0 0 824916175 784060186 397324488 604065915 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2058Value
def ProductNode2059 : WideExact := ProductNode2055 ^ 0
theorem ProductNode2059Value : ProductNode2059 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2059
  rw [ProductNode2055Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2059Value
def ProductNode2060 : WideExact := ProductNode2055 ^ 1
theorem ProductNode2060Value : ProductNode2060 = (word 1225990766 0 0 0 0 0 0 0) := by
  unfold ProductNode2060
  have hp := ProductNode2059Value
  change (ProductNode2055) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2055Value] at hp
  rw [ProductNode2055Value]
  exact product_power (word 1225990766 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1225990766 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1225990766 0 0 0 0 0 0 0 1225990766 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2060Value
def ProductNode2061 : WideExact := ProductNode2055 ^ 2
theorem ProductNode2061Value : ProductNode2061 = (word 112016742 0 0 0 0 0 0 0) := by
  unfold ProductNode2061
  have hp := ProductNode2060Value
  change (ProductNode2055) ^ 1 = (word 1225990766 0 0 0 0 0 0 0) at hp
  rw [ProductNode2055Value] at hp
  rw [ProductNode2055Value]
  exact product_power (word 1225990766 0 0 0 0 0 0 0) (word 1225990766 0 0 0 0 0 0 0) (word 112016742 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1225990766 0 0 0 0 0 0 0 1225990766 0 0 0 0 0 0 0 112016742 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2061Value
def ProductNode2062 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2061
theorem ProductNode2062Value : ProductNode2062 = (word 224033484 0 0 0 0 0 0 0) := by
  unfold ProductNode2062
  rw [ProductNode2061Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 112016742 0 0 0 0 0 0 0 224033484 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2062Value
def ProductNode2063 : WideExact := ProductNode2062 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2063Value : ProductNode2063 = (word 224033483 0 0 0 0 0 0 0) := by
  unfold ProductNode2063
  rw [ProductNode2062Value]
  exact product_sub (word 224033484 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 224033483 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 224033483 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 224033484 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2063Value
def ProductNode2064 : WideExact := ProductNode2063 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2064Value : ProductNode2064 = (word 224033482 0 0 0 0 0 0 0) := by
  unfold ProductNode2064
  rw [ProductNode2063Value]
  exact product_sub (word 224033483 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 224033482 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 224033482 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 224033483 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2064Value
def ProductNode2065 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode2064
theorem ProductNode2065Value : ProductNode2065 = (word 349884030 469567415 1921201765 1715373496 0 0 0 0) := by
  unfold ProductNode2065
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode2064Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 224033482 0 0 0 0 0 0 0 349884030 469567415 1921201765 1715373496 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2065Value
def ProductNode2066 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2065
theorem ProductNode2066Value : ProductNode2066 = (word 349884031 469567415 1921201765 1715373496 0 0 0 0) := by
  unfold ProductNode2066
  rw [ProductNode2065Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 349884030 469567415 1921201765 1715373496 0 0 0 0 349884031 469567415 1921201765 1715373496 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2066Value
def ProductNode2067 : WideExact := ProductNode2063 ^ 0
theorem ProductNode2067Value : ProductNode2067 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2067
  rw [ProductNode2063Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2067Value
def ProductNode2068 : WideExact := ProductNode2063 ^ 1
theorem ProductNode2068Value : ProductNode2068 = (word 224033483 0 0 0 0 0 0 0) := by
  unfold ProductNode2068
  have hp := ProductNode2067Value
  change (ProductNode2063) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2063Value] at hp
  rw [ProductNode2063Value]
  exact product_power (word 224033483 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 224033483 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 224033483 0 0 0 0 0 0 0 224033483 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2068Value
def ProductNode2069 : WideExact := ProductNode2063 ^ 2
theorem ProductNode2069Value : ProductNode2069 = (word 822525407 0 0 0 0 0 0 0) := by
  unfold ProductNode2069
  have hp := ProductNode2068Value
  change (ProductNode2063) ^ 1 = (word 224033483 0 0 0 0 0 0 0) at hp
  rw [ProductNode2063Value] at hp
  rw [ProductNode2063Value]
  exact product_power (word 224033483 0 0 0 0 0 0 0) (word 224033483 0 0 0 0 0 0 0) (word 822525407 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 224033483 0 0 0 0 0 0 0 224033483 0 0 0 0 0 0 0 822525407 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2069Value
def ProductNode2070 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2069
theorem ProductNode2070Value : ProductNode2070 = (word 1645050814 0 0 0 0 0 0 0) := by
  unfold ProductNode2070
  rw [ProductNode2069Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 822525407 0 0 0 0 0 0 0 1645050814 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2070Value
def ProductNode2071 : WideExact := ProductNode2070 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2071Value : ProductNode2071 = (word 1645050813 0 0 0 0 0 0 0) := by
  unfold ProductNode2071
  rw [ProductNode2070Value]
  exact product_sub (word 1645050814 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1645050813 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1645050813 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1645050814 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2071Value
def ProductNode2072 : WideExact := ProductNode2071 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2072Value : ProductNode2072 = (word 1645050812 0 0 0 0 0 0 0) := by
  unfold ProductNode2072
  rw [ProductNode2071Value]
  exact product_sub (word 1645050813 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1645050812 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1645050812 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1645050813 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2072Value
def ProductNode2073 : WideExact := (LiteralOpeningView.eK Final05Point) * ProductNode2072
theorem ProductNode2073Value : ProductNode2073 = (word 1693037125 715926687 113817924 203176482 0 0 0 0) := by
  unfold ProductNode2073
  rw [show (LiteralOpeningView.eK Final05Point) = (word 639854340 1505613629 721457992 715650501 0 0 0 0) from rfl]
  rw [ProductNode2072Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 1645050812 0 0 0 0 0 0 0 1693037125 715926687 113817924 203176482 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2073Value
def ProductNode2074 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2073
theorem ProductNode2074Value : ProductNode2074 = (word 1693037126 715926687 113817924 203176482 0 0 0 0) := by
  unfold ProductNode2074
  rw [ProductNode2073Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1693037125 715926687 113817924 203176482 0 0 0 0 1693037126 715926687 113817924 203176482 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2074Value
def ProductNode2075 : WideExact := ProductNode2071 ^ 0
theorem ProductNode2075Value : ProductNode2075 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2075
  rw [ProductNode2071Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2075Value
def ProductNode2076 : WideExact := ProductNode2071 ^ 1
theorem ProductNode2076Value : ProductNode2076 = (word 1645050813 0 0 0 0 0 0 0) := by
  unfold ProductNode2076
  have hp := ProductNode2075Value
  change (ProductNode2071) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2071Value] at hp
  rw [ProductNode2071Value]
  exact product_power (word 1645050813 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1645050813 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1645050813 0 0 0 0 0 0 0 1645050813 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2076Value
def ProductNode2077 : WideExact := ProductNode2071 ^ 2
theorem ProductNode2077Value : ProductNode2077 = (word 1277022318 0 0 0 0 0 0 0) := by
  unfold ProductNode2077
  have hp := ProductNode2076Value
  change (ProductNode2071) ^ 1 = (word 1645050813 0 0 0 0 0 0 0) at hp
  rw [ProductNode2071Value] at hp
  rw [ProductNode2071Value]
  exact product_power (word 1645050813 0 0 0 0 0 0 0) (word 1645050813 0 0 0 0 0 0 0) (word 1277022318 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1645050813 0 0 0 0 0 0 0 1645050813 0 0 0 0 0 0 0 1277022318 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2077Value
def ProductNode2078 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2077
theorem ProductNode2078Value : ProductNode2078 = (word 406560989 0 0 0 0 0 0 0) := by
  unfold ProductNode2078
  rw [ProductNode2077Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1277022318 0 0 0 0 0 0 0 406560989 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2078Value
def ProductNode2079 : WideExact := ProductNode2078 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2079Value : ProductNode2079 = (word 406560988 0 0 0 0 0 0 0) := by
  unfold ProductNode2079
  rw [ProductNode2078Value]
  exact product_sub (word 406560989 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 406560988 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 406560988 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 406560989 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2079Value
def ProductNode2080 : WideExact := ProductNode2074 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode2080Value : ProductNode2080 = (word 1693037126 715926687 113817924 203176482 0 0 0 0) := by
  unfold ProductNode2080
  rw [ProductNode2074Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode2080Value
def ProductNode2081 : WideExact := ProductNode2066 * ProductNode2080
theorem ProductNode2081Value : ProductNode2081 = (word 958206080 195768759 1879583495 1140431670 0 0 0 0) := by
  unfold ProductNode2081
  rw [ProductNode2066Value,ProductNode2080Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 349884031 469567415 1921201765 1715373496 0 0 0 0 1693037126 715926687 113817924 203176482 0 0 0 0 958206080 195768759 1879583495 1140431670 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2081Value
def ProductNode2082 : WideExact := ProductNode2058 * ProductNode2081
theorem ProductNode2082Value : ProductNode2082 = (word 545171902 1705587381 49357175 465645949 0 0 0 0) := by
  unfold ProductNode2082
  rw [ProductNode2058Value,ProductNode2081Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 824916175 784060186 397324488 604065915 0 0 0 0 958206080 195768759 1879583495 1140431670 0 0 0 0 545171902 1705587381 49357175 465645949 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2082Value
def ProductNode2083 : WideExact := ProductNode2050 * ProductNode2082
theorem ProductNode2083Value : ProductNode2083 = (word 829563832 800498067 873165147 1873411116 0 0 0 0) := by
  unfold ProductNode2083
  rw [ProductNode2050Value,ProductNode2082Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 629136372 719933498 1279437046 1928724326 0 0 0 0 545171902 1705587381 49357175 465645949 0 0 0 0 829563832 800498067 873165147 1873411116 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2083Value
def ProductNode2084 : WideExact := ProductNode2042 * ProductNode2083
theorem ProductNode2084Value : ProductNode2084 = (word 1497559533 261816888 1553027706 586137139 0 0 0 0) := by
  unfold ProductNode2084
  rw [ProductNode2042Value,ProductNode2083Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1421681371 713554641 1292981478 1924744775 0 0 0 0 829563832 800498067 873165147 1873411116 0 0 0 0 1497559533 261816888 1553027706 586137139 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2084Value
def ProductNode2085 : WideExact := ProductNode2034 * ProductNode2084
theorem ProductNode2085Value : ProductNode2085 = (word 17066017 1968511817 202714669 592919829 0 0 0 0) := by
  unfold ProductNode2085
  rw [ProductNode2034Value,ProductNode2084Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1991107119 1381335030 825437548 194573322 0 0 0 0 1497559533 261816888 1553027706 586137139 0 0 0 0 17066017 1968511817 202714669 592919829 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2085Value
def ProductNode2086 : WideExact := (word 1811256795 0 0 0 0 0 0 0) ^ 0
theorem ProductNode2086Value : ProductNode2086 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2086
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2086Value
def ProductNode2087 : WideExact := (word 1811256795 0 0 0 0 0 0 0) ^ 1
theorem ProductNode2087Value : ProductNode2087 = (word 1811256795 0 0 0 0 0 0 0) := by
  unfold ProductNode2087
  have hp := ProductNode2086Value
  change ((word 1811256795 0 0 0 0 0 0 0)) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 1811256795 0 0 0 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  exact product_power (word 1811256795 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1811256795 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1811256795 0 0 0 0 0 0 0 1811256795 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2087Value
def ProductNode2088 : WideExact := (word 1811256795 0 0 0 0 0 0 0) ^ 2
theorem ProductNode2088Value : ProductNode2088 = (word 435492628 0 0 0 0 0 0 0) := by
  unfold ProductNode2088
  have hp := ProductNode2087Value
  change ((word 1811256795 0 0 0 0 0 0 0)) ^ 1 = (word 1811256795 0 0 0 0 0 0 0) at hp
  change (word 1811256795 0 0 0 0 0 0 0) ^ 1 = (word 1811256795 0 0 0 0 0 0 0) at hp
  exact product_power (word 1811256795 0 0 0 0 0 0 0) (word 1811256795 0 0 0 0 0 0 0) (word 435492628 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1811256795 0 0 0 0 0 0 0 1811256795 0 0 0 0 0 0 0 435492628 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2088Value
def ProductNode2089 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2088
theorem ProductNode2089Value : ProductNode2089 = (word 870985256 0 0 0 0 0 0 0) := by
  unfold ProductNode2089
  rw [ProductNode2088Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 435492628 0 0 0 0 0 0 0 870985256 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2089Value
def ProductNode2090 : WideExact := ProductNode2089 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2090Value : ProductNode2090 = (word 870985255 0 0 0 0 0 0 0) := by
  unfold ProductNode2090
  rw [ProductNode2089Value]
  exact product_sub (word 870985256 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 870985255 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 870985255 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 870985256 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2090Value
def ProductNode2091 : WideExact := ProductNode2090 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2091Value : ProductNode2091 = (word 870985254 0 0 0 0 0 0 0) := by
  unfold ProductNode2091
  rw [ProductNode2090Value]
  exact product_sub (word 870985255 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 870985254 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 870985254 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 870985255 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2091Value
def ProductNode2092 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode2091
theorem ProductNode2092Value : ProductNode2092 = (word 1572386509 884134253 520865351 782305871 0 0 0 0) := by
  unfold ProductNode2092
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode2091Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 870985254 0 0 0 0 0 0 0 1572386509 884134253 520865351 782305871 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2092Value
def ProductNode2093 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2092
theorem ProductNode2093Value : ProductNode2093 = (word 1572386510 884134253 520865351 782305871 0 0 0 0) := by
  unfold ProductNode2093
  rw [ProductNode2092Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1572386509 884134253 520865351 782305871 0 0 0 0 1572386510 884134253 520865351 782305871 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2093Value
def ProductNode2094 : WideExact := ProductNode2090 ^ 0
theorem ProductNode2094Value : ProductNode2094 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2094
  rw [ProductNode2090Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2094Value
def ProductNode2095 : WideExact := ProductNode2090 ^ 1
theorem ProductNode2095Value : ProductNode2095 = (word 870985255 0 0 0 0 0 0 0) := by
  unfold ProductNode2095
  have hp := ProductNode2094Value
  change (ProductNode2090) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2090Value] at hp
  rw [ProductNode2090Value]
  exact product_power (word 870985255 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 870985255 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 870985255 0 0 0 0 0 0 0 870985255 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2095Value
def ProductNode2096 : WideExact := ProductNode2090 ^ 2
theorem ProductNode2096Value : ProductNode2096 = (word 111956777 0 0 0 0 0 0 0) := by
  unfold ProductNode2096
  have hp := ProductNode2095Value
  change (ProductNode2090) ^ 1 = (word 870985255 0 0 0 0 0 0 0) at hp
  rw [ProductNode2090Value] at hp
  rw [ProductNode2090Value]
  exact product_power (word 870985255 0 0 0 0 0 0 0) (word 870985255 0 0 0 0 0 0 0) (word 111956777 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 870985255 0 0 0 0 0 0 0 870985255 0 0 0 0 0 0 0 111956777 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2096Value
def ProductNode2097 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2096
theorem ProductNode2097Value : ProductNode2097 = (word 223913554 0 0 0 0 0 0 0) := by
  unfold ProductNode2097
  rw [ProductNode2096Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 111956777 0 0 0 0 0 0 0 223913554 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2097Value
def ProductNode2098 : WideExact := ProductNode2097 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2098Value : ProductNode2098 = (word 223913553 0 0 0 0 0 0 0) := by
  unfold ProductNode2098
  rw [ProductNode2097Value]
  exact product_sub (word 223913554 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 223913553 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 223913553 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 223913554 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2098Value
def ProductNode2099 : WideExact := ProductNode2098 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2099Value : ProductNode2099 = (word 223913552 0 0 0 0 0 0 0) := by
  unfold ProductNode2099
  rw [ProductNode2098Value]
  exact product_sub (word 223913553 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 223913552 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 223913552 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 223913553 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2099Value
end AspisRefine.PinnedArithmetic
