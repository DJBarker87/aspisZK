import AspisPinnedProductChunk27
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1
def ProductNode2100 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode2099
theorem ProductNode2100Value : ProductNode2100 = (word 1457383017 487737252 1065288323 1282884401 0 0 0 0) := by
  unfold ProductNode2100
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode2099Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 223913552 0 0 0 0 0 0 0 1457383017 487737252 1065288323 1282884401 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2100Value
def ProductNode2101 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2100
theorem ProductNode2101Value : ProductNode2101 = (word 1457383018 487737252 1065288323 1282884401 0 0 0 0) := by
  unfold ProductNode2101
  rw [ProductNode2100Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1457383017 487737252 1065288323 1282884401 0 0 0 0 1457383018 487737252 1065288323 1282884401 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2101Value
def ProductNode2102 : WideExact := ProductNode2098 ^ 0
theorem ProductNode2102Value : ProductNode2102 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2102
  rw [ProductNode2098Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2102Value
def ProductNode2103 : WideExact := ProductNode2098 ^ 1
theorem ProductNode2103Value : ProductNode2103 = (word 223913553 0 0 0 0 0 0 0) := by
  unfold ProductNode2103
  have hp := ProductNode2102Value
  change (ProductNode2098) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2098Value] at hp
  rw [ProductNode2098Value]
  exact product_power (word 223913553 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 223913553 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 223913553 0 0 0 0 0 0 0 223913553 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2103Value
def ProductNode2104 : WideExact := ProductNode2098 ^ 2
theorem ProductNode2104Value : ProductNode2104 = (word 2132894926 0 0 0 0 0 0 0) := by
  unfold ProductNode2104
  have hp := ProductNode2103Value
  change (ProductNode2098) ^ 1 = (word 223913553 0 0 0 0 0 0 0) at hp
  rw [ProductNode2098Value] at hp
  rw [ProductNode2098Value]
  exact product_power (word 223913553 0 0 0 0 0 0 0) (word 223913553 0 0 0 0 0 0 0) (word 2132894926 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 223913553 0 0 0 0 0 0 0 223913553 0 0 0 0 0 0 0 2132894926 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2104Value
def ProductNode2105 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2104
theorem ProductNode2105Value : ProductNode2105 = (word 2118306205 0 0 0 0 0 0 0) := by
  unfold ProductNode2105
  rw [ProductNode2104Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 2132894926 0 0 0 0 0 0 0 2118306205 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2105Value
def ProductNode2106 : WideExact := ProductNode2105 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2106Value : ProductNode2106 = (word 2118306204 0 0 0 0 0 0 0) := by
  unfold ProductNode2106
  rw [ProductNode2105Value]
  exact product_sub (word 2118306205 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 2118306204 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 2118306204 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2118306205 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2106Value
def ProductNode2107 : WideExact := ProductNode2106 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2107Value : ProductNode2107 = (word 2118306203 0 0 0 0 0 0 0) := by
  unfold ProductNode2107
  rw [ProductNode2106Value]
  exact product_sub (word 2118306204 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 2118306203 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 2118306203 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2118306204 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2107Value
def ProductNode2108 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode2107
theorem ProductNode2108Value : ProductNode2108 = (word 626085416 480146912 363389482 1733724545 0 0 0 0) := by
  unfold ProductNode2108
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode2107Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 2118306203 0 0 0 0 0 0 0 626085416 480146912 363389482 1733724545 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2108Value
def ProductNode2109 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2108
theorem ProductNode2109Value : ProductNode2109 = (word 626085417 480146912 363389482 1733724545 0 0 0 0) := by
  unfold ProductNode2109
  rw [ProductNode2108Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 626085416 480146912 363389482 1733724545 0 0 0 0 626085417 480146912 363389482 1733724545 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2109Value
def ProductNode2110 : WideExact := ProductNode2106 ^ 0
theorem ProductNode2110Value : ProductNode2110 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2110
  rw [ProductNode2106Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2110Value
def ProductNode2111 : WideExact := ProductNode2106 ^ 1
theorem ProductNode2111Value : ProductNode2111 = (word 2118306204 0 0 0 0 0 0 0) := by
  unfold ProductNode2111
  have hp := ProductNode2110Value
  change (ProductNode2106) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2106Value] at hp
  rw [ProductNode2106Value]
  exact product_power (word 2118306204 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 2118306204 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2118306204 0 0 0 0 0 0 0 2118306204 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2111Value
def ProductNode2112 : WideExact := ProductNode2106 ^ 2
theorem ProductNode2112Value : ProductNode2112 = (word 532805333 0 0 0 0 0 0 0) := by
  unfold ProductNode2112
  have hp := ProductNode2111Value
  change (ProductNode2106) ^ 1 = (word 2118306204 0 0 0 0 0 0 0) at hp
  rw [ProductNode2106Value] at hp
  rw [ProductNode2106Value]
  exact product_power (word 2118306204 0 0 0 0 0 0 0) (word 2118306204 0 0 0 0 0 0 0) (word 532805333 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2118306204 0 0 0 0 0 0 0 2118306204 0 0 0 0 0 0 0 532805333 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2112Value
def ProductNode2113 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2112
theorem ProductNode2113Value : ProductNode2113 = (word 1065610666 0 0 0 0 0 0 0) := by
  unfold ProductNode2113
  rw [ProductNode2112Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 532805333 0 0 0 0 0 0 0 1065610666 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2113Value
def ProductNode2114 : WideExact := ProductNode2113 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2114Value : ProductNode2114 = (word 1065610665 0 0 0 0 0 0 0) := by
  unfold ProductNode2114
  rw [ProductNode2113Value]
  exact product_sub (word 1065610666 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1065610665 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1065610665 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1065610666 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2114Value
def ProductNode2115 : WideExact := ProductNode2114 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2115Value : ProductNode2115 = (word 1065610664 0 0 0 0 0 0 0) := by
  unfold ProductNode2115
  rw [ProductNode2114Value]
  exact product_sub (word 1065610665 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1065610664 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1065610664 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1065610665 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2115Value
def ProductNode2116 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode2115
theorem ProductNode2116Value : ProductNode2116 = (word 1224018224 2134241240 365731152 1499037068 0 0 0 0) := by
  unfold ProductNode2116
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode2115Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 1065610664 0 0 0 0 0 0 0 1224018224 2134241240 365731152 1499037068 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2116Value
def ProductNode2117 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2116
theorem ProductNode2117Value : ProductNode2117 = (word 1224018225 2134241240 365731152 1499037068 0 0 0 0) := by
  unfold ProductNode2117
  rw [ProductNode2116Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1224018224 2134241240 365731152 1499037068 0 0 0 0 1224018225 2134241240 365731152 1499037068 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2117Value
def ProductNode2118 : WideExact := ProductNode2114 ^ 0
theorem ProductNode2118Value : ProductNode2118 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2118
  rw [ProductNode2114Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2118Value
def ProductNode2119 : WideExact := ProductNode2114 ^ 1
theorem ProductNode2119Value : ProductNode2119 = (word 1065610665 0 0 0 0 0 0 0) := by
  unfold ProductNode2119
  have hp := ProductNode2118Value
  change (ProductNode2114) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2114Value] at hp
  rw [ProductNode2114Value]
  exact product_power (word 1065610665 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1065610665 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1065610665 0 0 0 0 0 0 0 1065610665 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2119Value
def ProductNode2120 : WideExact := ProductNode2114 ^ 2
theorem ProductNode2120Value : ProductNode2120 = (word 1696382845 0 0 0 0 0 0 0) := by
  unfold ProductNode2120
  have hp := ProductNode2119Value
  change (ProductNode2114) ^ 1 = (word 1065610665 0 0 0 0 0 0 0) at hp
  rw [ProductNode2114Value] at hp
  rw [ProductNode2114Value]
  exact product_power (word 1065610665 0 0 0 0 0 0 0) (word 1065610665 0 0 0 0 0 0 0) (word 1696382845 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1065610665 0 0 0 0 0 0 0 1065610665 0 0 0 0 0 0 0 1696382845 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2120Value
def ProductNode2121 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2120
theorem ProductNode2121Value : ProductNode2121 = (word 1245282043 0 0 0 0 0 0 0) := by
  unfold ProductNode2121
  rw [ProductNode2120Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1696382845 0 0 0 0 0 0 0 1245282043 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2121Value
def ProductNode2122 : WideExact := ProductNode2121 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2122Value : ProductNode2122 = (word 1245282042 0 0 0 0 0 0 0) := by
  unfold ProductNode2122
  rw [ProductNode2121Value]
  exact product_sub (word 1245282043 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1245282042 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1245282042 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1245282043 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2122Value
def ProductNode2123 : WideExact := ProductNode2122 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2123Value : ProductNode2123 = (word 1245282041 0 0 0 0 0 0 0) := by
  unfold ProductNode2123
  rw [ProductNode2122Value]
  exact product_sub (word 1245282042 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1245282041 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1245282041 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1245282042 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2123Value
def ProductNode2124 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode2123
theorem ProductNode2124Value : ProductNode2124 = (word 1219823634 2143653376 1188279084 342761751 0 0 0 0) := by
  unfold ProductNode2124
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode2123Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 1245282041 0 0 0 0 0 0 0 1219823634 2143653376 1188279084 342761751 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2124Value
def ProductNode2125 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2124
theorem ProductNode2125Value : ProductNode2125 = (word 1219823635 2143653376 1188279084 342761751 0 0 0 0) := by
  unfold ProductNode2125
  rw [ProductNode2124Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1219823634 2143653376 1188279084 342761751 0 0 0 0 1219823635 2143653376 1188279084 342761751 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2125Value
def ProductNode2126 : WideExact := ProductNode2122 ^ 0
theorem ProductNode2126Value : ProductNode2126 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2126
  rw [ProductNode2122Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2126Value
def ProductNode2127 : WideExact := ProductNode2122 ^ 1
theorem ProductNode2127Value : ProductNode2127 = (word 1245282042 0 0 0 0 0 0 0) := by
  unfold ProductNode2127
  have hp := ProductNode2126Value
  change (ProductNode2122) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2122Value] at hp
  rw [ProductNode2122Value]
  exact product_power (word 1245282042 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1245282042 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1245282042 0 0 0 0 0 0 0 1245282042 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2127Value
def ProductNode2128 : WideExact := ProductNode2122 ^ 2
theorem ProductNode2128Value : ProductNode2128 = (word 2103025864 0 0 0 0 0 0 0) := by
  unfold ProductNode2128
  have hp := ProductNode2127Value
  change (ProductNode2122) ^ 1 = (word 1245282042 0 0 0 0 0 0 0) at hp
  rw [ProductNode2122Value] at hp
  rw [ProductNode2122Value]
  exact product_power (word 1245282042 0 0 0 0 0 0 0) (word 1245282042 0 0 0 0 0 0 0) (word 2103025864 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1245282042 0 0 0 0 0 0 0 1245282042 0 0 0 0 0 0 0 2103025864 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2128Value
def ProductNode2129 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2128
theorem ProductNode2129Value : ProductNode2129 = (word 2058568081 0 0 0 0 0 0 0) := by
  unfold ProductNode2129
  rw [ProductNode2128Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 2103025864 0 0 0 0 0 0 0 2058568081 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2129Value
def ProductNode2130 : WideExact := ProductNode2129 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2130Value : ProductNode2130 = (word 2058568080 0 0 0 0 0 0 0) := by
  unfold ProductNode2130
  rw [ProductNode2129Value]
  exact product_sub (word 2058568081 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 2058568080 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 2058568080 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2058568081 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2130Value
def ProductNode2131 : WideExact := ProductNode2130 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2131Value : ProductNode2131 = (word 2058568079 0 0 0 0 0 0 0) := by
  unfold ProductNode2131
  rw [ProductNode2130Value]
  exact product_sub (word 2058568080 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 2058568079 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 2058568079 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2058568080 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2131Value
def ProductNode2132 : WideExact := (LiteralOpeningView.eK Final05Point) * ProductNode2131
theorem ProductNode2132Value : ProductNode2132 = (word 1598666358 1012881067 524833389 1557930245 0 0 0 0) := by
  unfold ProductNode2132
  rw [show (LiteralOpeningView.eK Final05Point) = (word 639854340 1505613629 721457992 715650501 0 0 0 0) from rfl]
  rw [ProductNode2131Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 2058568079 0 0 0 0 0 0 0 1598666358 1012881067 524833389 1557930245 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2132Value
def ProductNode2133 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2132
theorem ProductNode2133Value : ProductNode2133 = (word 1598666359 1012881067 524833389 1557930245 0 0 0 0) := by
  unfold ProductNode2133
  rw [ProductNode2132Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1598666358 1012881067 524833389 1557930245 0 0 0 0 1598666359 1012881067 524833389 1557930245 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2133Value
def ProductNode2134 : WideExact := ProductNode2130 ^ 0
theorem ProductNode2134Value : ProductNode2134 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2134
  rw [ProductNode2130Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2134Value
def ProductNode2135 : WideExact := ProductNode2130 ^ 1
theorem ProductNode2135Value : ProductNode2135 = (word 2058568080 0 0 0 0 0 0 0) := by
  unfold ProductNode2135
  have hp := ProductNode2134Value
  change (ProductNode2130) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2130Value] at hp
  rw [ProductNode2130Value]
  exact product_power (word 2058568080 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 2058568080 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2058568080 0 0 0 0 0 0 0 2058568080 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2135Value
def ProductNode2136 : WideExact := ProductNode2130 ^ 2
theorem ProductNode2136Value : ProductNode2136 = (word 1976115460 0 0 0 0 0 0 0) := by
  unfold ProductNode2136
  have hp := ProductNode2135Value
  change (ProductNode2130) ^ 1 = (word 2058568080 0 0 0 0 0 0 0) at hp
  rw [ProductNode2130Value] at hp
  rw [ProductNode2130Value]
  exact product_power (word 2058568080 0 0 0 0 0 0 0) (word 2058568080 0 0 0 0 0 0 0) (word 1976115460 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2058568080 0 0 0 0 0 0 0 2058568080 0 0 0 0 0 0 0 1976115460 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2136Value
def ProductNode2137 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2136
theorem ProductNode2137Value : ProductNode2137 = (word 1804747273 0 0 0 0 0 0 0) := by
  unfold ProductNode2137
  rw [ProductNode2136Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1976115460 0 0 0 0 0 0 0 1804747273 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2137Value
def ProductNode2138 : WideExact := ProductNode2137 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2138Value : ProductNode2138 = (word 1804747272 0 0 0 0 0 0 0) := by
  unfold ProductNode2138
  rw [ProductNode2137Value]
  exact product_sub (word 1804747273 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1804747272 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1804747272 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1804747273 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2138Value
def ProductNode2139 : WideExact := ProductNode2133 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode2139Value : ProductNode2139 = (word 1598666359 1012881067 524833389 1557930245 0 0 0 0) := by
  unfold ProductNode2139
  rw [ProductNode2133Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode2139Value
def ProductNode2140 : WideExact := ProductNode2125 * ProductNode2139
theorem ProductNode2140Value : ProductNode2140 = (word 2022480228 282682025 1864483023 659288707 0 0 0 0) := by
  unfold ProductNode2140
  rw [ProductNode2125Value,ProductNode2139Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1219823635 2143653376 1188279084 342761751 0 0 0 0 1598666359 1012881067 524833389 1557930245 0 0 0 0 2022480228 282682025 1864483023 659288707 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2140Value
def ProductNode2141 : WideExact := ProductNode2117 * ProductNode2140
theorem ProductNode2141Value : ProductNode2141 = (word 1984291198 568598911 2125313378 474811996 0 0 0 0) := by
  unfold ProductNode2141
  rw [ProductNode2117Value,ProductNode2140Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1224018225 2134241240 365731152 1499037068 0 0 0 0 2022480228 282682025 1864483023 659288707 0 0 0 0 1984291198 568598911 2125313378 474811996 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2141Value
def ProductNode2142 : WideExact := ProductNode2109 * ProductNode2141
theorem ProductNode2142Value : ProductNode2142 = (word 1833723379 887166428 1514241872 378398982 0 0 0 0) := by
  unfold ProductNode2142
  rw [ProductNode2109Value,ProductNode2141Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 626085417 480146912 363389482 1733724545 0 0 0 0 1984291198 568598911 2125313378 474811996 0 0 0 0 1833723379 887166428 1514241872 378398982 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2142Value
def ProductNode2143 : WideExact := ProductNode2101 * ProductNode2142
theorem ProductNode2143Value : ProductNode2143 = (word 1744778907 1316419257 1438396766 1128678562 0 0 0 0) := by
  unfold ProductNode2143
  rw [ProductNode2101Value,ProductNode2142Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1457383018 487737252 1065288323 1282884401 0 0 0 0 1833723379 887166428 1514241872 378398982 0 0 0 0 1744778907 1316419257 1438396766 1128678562 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2143Value
def ProductNode2144 : WideExact := ProductNode2093 * ProductNode2143
theorem ProductNode2144Value : ProductNode2144 = (word 1198429672 1245696850 2066977117 1814923276 0 0 0 0) := by
  unfold ProductNode2144
  rw [ProductNode2093Value,ProductNode2143Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1572386510 884134253 520865351 782305871 0 0 0 0 1744778907 1316419257 1438396766 1128678562 0 0 0 0 1198429672 1245696850 2066977117 1814923276 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2144Value
def ProductNode2145 : WideExact := (word 1880838894 0 0 0 0 0 0 0) ^ 0
theorem ProductNode2145Value : ProductNode2145 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2145
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2145Value
def ProductNode2146 : WideExact := (word 1880838894 0 0 0 0 0 0 0) ^ 1
theorem ProductNode2146Value : ProductNode2146 = (word 1880838894 0 0 0 0 0 0 0) := by
  unfold ProductNode2146
  have hp := ProductNode2145Value
  change ((word 1880838894 0 0 0 0 0 0 0)) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 1880838894 0 0 0 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  exact product_power (word 1880838894 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1880838894 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1880838894 0 0 0 0 0 0 0 1880838894 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2146Value
def ProductNode2147 : WideExact := (word 1880838894 0 0 0 0 0 0 0) ^ 2
theorem ProductNode2147Value : ProductNode2147 = (word 994126906 0 0 0 0 0 0 0) := by
  unfold ProductNode2147
  have hp := ProductNode2146Value
  change ((word 1880838894 0 0 0 0 0 0 0)) ^ 1 = (word 1880838894 0 0 0 0 0 0 0) at hp
  change (word 1880838894 0 0 0 0 0 0 0) ^ 1 = (word 1880838894 0 0 0 0 0 0 0) at hp
  exact product_power (word 1880838894 0 0 0 0 0 0 0) (word 1880838894 0 0 0 0 0 0 0) (word 994126906 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1880838894 0 0 0 0 0 0 0 1880838894 0 0 0 0 0 0 0 994126906 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2147Value
def ProductNode2148 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2147
theorem ProductNode2148Value : ProductNode2148 = (word 1988253812 0 0 0 0 0 0 0) := by
  unfold ProductNode2148
  rw [ProductNode2147Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 994126906 0 0 0 0 0 0 0 1988253812 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2148Value
def ProductNode2149 : WideExact := ProductNode2148 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2149Value : ProductNode2149 = (word 1988253811 0 0 0 0 0 0 0) := by
  unfold ProductNode2149
  rw [ProductNode2148Value]
  exact product_sub (word 1988253812 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1988253811 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1988253811 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1988253812 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2149Value
def ProductNode2150 : WideExact := ProductNode2149 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2150Value : ProductNode2150 = (word 1988253810 0 0 0 0 0 0 0) := by
  unfold ProductNode2150
  rw [ProductNode2149Value]
  exact product_sub (word 1988253811 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1988253810 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1988253810 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1988253811 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2150Value
def ProductNode2151 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode2150
theorem ProductNode2151Value : ProductNode2151 = (word 1868744209 1090592164 733803396 1360848149 0 0 0 0) := by
  unfold ProductNode2151
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode2150Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 1988253810 0 0 0 0 0 0 0 1868744209 1090592164 733803396 1360848149 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2151Value
def ProductNode2152 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2151
theorem ProductNode2152Value : ProductNode2152 = (word 1868744210 1090592164 733803396 1360848149 0 0 0 0) := by
  unfold ProductNode2152
  rw [ProductNode2151Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1868744209 1090592164 733803396 1360848149 0 0 0 0 1868744210 1090592164 733803396 1360848149 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2152Value
def ProductNode2153 : WideExact := ProductNode2149 ^ 0
theorem ProductNode2153Value : ProductNode2153 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2153
  rw [ProductNode2149Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2153Value
def ProductNode2154 : WideExact := ProductNode2149 ^ 1
theorem ProductNode2154Value : ProductNode2154 = (word 1988253811 0 0 0 0 0 0 0) := by
  unfold ProductNode2154
  have hp := ProductNode2153Value
  change (ProductNode2149) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2149Value] at hp
  rw [ProductNode2149Value]
  exact product_power (word 1988253811 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1988253811 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1988253811 0 0 0 0 0 0 0 1988253811 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2154Value
def ProductNode2155 : WideExact := ProductNode2149 ^ 2
theorem ProductNode2155Value : ProductNode2155 = (word 1695816569 0 0 0 0 0 0 0) := by
  unfold ProductNode2155
  have hp := ProductNode2154Value
  change (ProductNode2149) ^ 1 = (word 1988253811 0 0 0 0 0 0 0) at hp
  rw [ProductNode2149Value] at hp
  rw [ProductNode2149Value]
  exact product_power (word 1988253811 0 0 0 0 0 0 0) (word 1988253811 0 0 0 0 0 0 0) (word 1695816569 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1988253811 0 0 0 0 0 0 0 1988253811 0 0 0 0 0 0 0 1695816569 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2155Value
def ProductNode2156 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2155
theorem ProductNode2156Value : ProductNode2156 = (word 1244149491 0 0 0 0 0 0 0) := by
  unfold ProductNode2156
  rw [ProductNode2155Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1695816569 0 0 0 0 0 0 0 1244149491 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2156Value
def ProductNode2157 : WideExact := ProductNode2156 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2157Value : ProductNode2157 = (word 1244149490 0 0 0 0 0 0 0) := by
  unfold ProductNode2157
  rw [ProductNode2156Value]
  exact product_sub (word 1244149491 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1244149490 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1244149490 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1244149491 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2157Value
def ProductNode2158 : WideExact := ProductNode2157 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2158Value : ProductNode2158 = (word 1244149489 0 0 0 0 0 0 0) := by
  unfold ProductNode2158
  rw [ProductNode2157Value]
  exact product_sub (word 1244149490 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1244149489 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1244149489 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1244149490 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2158Value
def ProductNode2159 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode2158
theorem ProductNode2159Value : ProductNode2159 = (word 2117823267 1077027589 1368944402 1515459101 0 0 0 0) := by
  unfold ProductNode2159
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode2158Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 1244149489 0 0 0 0 0 0 0 2117823267 1077027589 1368944402 1515459101 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2159Value
def ProductNode2160 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2159
theorem ProductNode2160Value : ProductNode2160 = (word 2117823268 1077027589 1368944402 1515459101 0 0 0 0) := by
  unfold ProductNode2160
  rw [ProductNode2159Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2117823267 1077027589 1368944402 1515459101 0 0 0 0 2117823268 1077027589 1368944402 1515459101 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2160Value
def ProductNode2161 : WideExact := ProductNode2157 ^ 0
theorem ProductNode2161Value : ProductNode2161 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2161
  rw [ProductNode2157Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2161Value
def ProductNode2162 : WideExact := ProductNode2157 ^ 1
theorem ProductNode2162Value : ProductNode2162 = (word 1244149490 0 0 0 0 0 0 0) := by
  unfold ProductNode2162
  have hp := ProductNode2161Value
  change (ProductNode2157) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2157Value] at hp
  rw [ProductNode2157Value]
  exact product_power (word 1244149490 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1244149490 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1244149490 0 0 0 0 0 0 0 1244149490 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2162Value
def ProductNode2163 : WideExact := ProductNode2157 ^ 2
theorem ProductNode2163Value : ProductNode2163 = (word 1247906030 0 0 0 0 0 0 0) := by
  unfold ProductNode2163
  have hp := ProductNode2162Value
  change (ProductNode2157) ^ 1 = (word 1244149490 0 0 0 0 0 0 0) at hp
  rw [ProductNode2157Value] at hp
  rw [ProductNode2157Value]
  exact product_power (word 1244149490 0 0 0 0 0 0 0) (word 1244149490 0 0 0 0 0 0 0) (word 1247906030 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1244149490 0 0 0 0 0 0 0 1244149490 0 0 0 0 0 0 0 1247906030 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2163Value
def ProductNode2164 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2163
theorem ProductNode2164Value : ProductNode2164 = (word 348328413 0 0 0 0 0 0 0) := by
  unfold ProductNode2164
  rw [ProductNode2163Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1247906030 0 0 0 0 0 0 0 348328413 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2164Value
def ProductNode2165 : WideExact := ProductNode2164 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2165Value : ProductNode2165 = (word 348328412 0 0 0 0 0 0 0) := by
  unfold ProductNode2165
  rw [ProductNode2164Value]
  exact product_sub (word 348328413 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 348328412 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 348328412 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 348328413 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2165Value
def ProductNode2166 : WideExact := ProductNode2165 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2166Value : ProductNode2166 = (word 348328411 0 0 0 0 0 0 0) := by
  unfold ProductNode2166
  rw [ProductNode2165Value]
  exact product_sub (word 348328412 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 348328411 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 348328411 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 348328412 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2166Value
def ProductNode2167 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode2166
theorem ProductNode2167Value : ProductNode2167 = (word 1994370694 674224927 1155390694 1242714201 0 0 0 0) := by
  unfold ProductNode2167
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode2166Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 348328411 0 0 0 0 0 0 0 1994370694 674224927 1155390694 1242714201 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2167Value
def ProductNode2168 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2167
theorem ProductNode2168Value : ProductNode2168 = (word 1994370695 674224927 1155390694 1242714201 0 0 0 0) := by
  unfold ProductNode2168
  rw [ProductNode2167Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1994370694 674224927 1155390694 1242714201 0 0 0 0 1994370695 674224927 1155390694 1242714201 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2168Value
def ProductNode2169 : WideExact := ProductNode2165 ^ 0
theorem ProductNode2169Value : ProductNode2169 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2169
  rw [ProductNode2165Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2169Value
def ProductNode2170 : WideExact := ProductNode2165 ^ 1
theorem ProductNode2170Value : ProductNode2170 = (word 348328412 0 0 0 0 0 0 0) := by
  unfold ProductNode2170
  have hp := ProductNode2169Value
  change (ProductNode2165) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2165Value] at hp
  rw [ProductNode2165Value]
  exact product_power (word 348328412 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 348328412 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 348328412 0 0 0 0 0 0 0 348328412 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2170Value
def ProductNode2171 : WideExact := ProductNode2165 ^ 2
theorem ProductNode2171Value : ProductNode2171 = (word 432346093 0 0 0 0 0 0 0) := by
  unfold ProductNode2171
  have hp := ProductNode2170Value
  change (ProductNode2165) ^ 1 = (word 348328412 0 0 0 0 0 0 0) at hp
  rw [ProductNode2165Value] at hp
  rw [ProductNode2165Value]
  exact product_power (word 348328412 0 0 0 0 0 0 0) (word 348328412 0 0 0 0 0 0 0) (word 432346093 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 348328412 0 0 0 0 0 0 0 348328412 0 0 0 0 0 0 0 432346093 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2171Value
def ProductNode2172 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2171
theorem ProductNode2172Value : ProductNode2172 = (word 864692186 0 0 0 0 0 0 0) := by
  unfold ProductNode2172
  rw [ProductNode2171Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 432346093 0 0 0 0 0 0 0 864692186 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2172Value
def ProductNode2173 : WideExact := ProductNode2172 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2173Value : ProductNode2173 = (word 864692185 0 0 0 0 0 0 0) := by
  unfold ProductNode2173
  rw [ProductNode2172Value]
  exact product_sub (word 864692186 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 864692185 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 864692185 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 864692186 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2173Value
def ProductNode2174 : WideExact := ProductNode2173 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2174Value : ProductNode2174 = (word 864692184 0 0 0 0 0 0 0) := by
  unfold ProductNode2174
  rw [ProductNode2173Value]
  exact product_sub (word 864692185 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 864692184 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 864692184 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 864692185 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2174Value
end AspisRefine.PinnedArithmetic
