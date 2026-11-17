import AspisPinnedProductChunk27
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1
attribute [local irreducible] word
def ProductNode2100 : WideExact := (word 1811256795 0 0 0 0 0 0 0) ^ 2
theorem ProductNode2100Value : ProductNode2100 = (word 435492628 0 0 0 0 0 0 0) := by
  unfold ProductNode2100
  have hp := ProductNode2099Value
  change ((word 1811256795 0 0 0 0 0 0 0)) ^ 1 = (word 1811256795 0 0 0 0 0 0 0) at hp
  change (word 1811256795 0 0 0 0 0 0 0) ^ 1 = (word 1811256795 0 0 0 0 0 0 0) at hp
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1811256795 0 0 0 0 0 0 0 1811256795 0 0 0 0 0 0 0 435492628 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2100Value
def ProductNode2101 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2100
theorem ProductNode2101Value : ProductNode2101 = (word 870985256 0 0 0 0 0 0 0) := by
  unfold ProductNode2101
  rw [ProductNode2100Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 435492628 0 0 0 0 0 0 0 870985256 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2101Value
def ProductNode2102 : WideExact := ProductNode2101 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2102Value : ProductNode2102 = (word 870985255 0 0 0 0 0 0 0) := by
  unfold ProductNode2102
  rw [ProductNode2101Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 870985255 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 870985256 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2102Value
def ProductNode2103 : WideExact := ProductNode2102 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2103Value : ProductNode2103 = (word 870985254 0 0 0 0 0 0 0) := by
  unfold ProductNode2103
  rw [ProductNode2102Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 870985254 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 870985255 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2103Value
def ProductNode2104 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode2103
theorem ProductNode2104Value : ProductNode2104 = (word 1572386509 884134253 520865351 782305871 0 0 0 0) := by
  unfold ProductNode2104
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode2103Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 870985254 0 0 0 0 0 0 0 1572386509 884134253 520865351 782305871 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2104Value
def ProductNode2105 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2104
theorem ProductNode2105Value : ProductNode2105 = (word 1572386510 884134253 520865351 782305871 0 0 0 0) := by
  unfold ProductNode2105
  rw [ProductNode2104Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1572386509 884134253 520865351 782305871 0 0 0 0 1572386510 884134253 520865351 782305871 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2105Value
def ProductNode2106 : WideExact := ProductNode2102 ^ 0
theorem ProductNode2106Value : ProductNode2106 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2106
  rw [ProductNode2102Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2106Value
def ProductNode2107 : WideExact := ProductNode2102 ^ 1
theorem ProductNode2107Value : ProductNode2107 = (word 870985255 0 0 0 0 0 0 0) := by
  unfold ProductNode2107
  have hp := ProductNode2106Value
  change (ProductNode2102) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2102Value] at hp
  rw [ProductNode2102Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 870985255 0 0 0 0 0 0 0 870985255 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2107Value
def ProductNode2108 : WideExact := ProductNode2102 ^ 2
theorem ProductNode2108Value : ProductNode2108 = (word 111956777 0 0 0 0 0 0 0) := by
  unfold ProductNode2108
  have hp := ProductNode2107Value
  change (ProductNode2102) ^ 1 = (word 870985255 0 0 0 0 0 0 0) at hp
  rw [ProductNode2102Value] at hp
  rw [ProductNode2102Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 870985255 0 0 0 0 0 0 0 870985255 0 0 0 0 0 0 0 111956777 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2108Value
def ProductNode2109 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2108
theorem ProductNode2109Value : ProductNode2109 = (word 223913554 0 0 0 0 0 0 0) := by
  unfold ProductNode2109
  rw [ProductNode2108Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 111956777 0 0 0 0 0 0 0 223913554 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2109Value
def ProductNode2110 : WideExact := ProductNode2109 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2110Value : ProductNode2110 = (word 223913553 0 0 0 0 0 0 0) := by
  unfold ProductNode2110
  rw [ProductNode2109Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 223913553 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 223913554 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2110Value
def ProductNode2111 : WideExact := ProductNode2110 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2111Value : ProductNode2111 = (word 223913552 0 0 0 0 0 0 0) := by
  unfold ProductNode2111
  rw [ProductNode2110Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 223913552 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 223913553 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2111Value
def ProductNode2112 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode2111
theorem ProductNode2112Value : ProductNode2112 = (word 1457383017 487737252 1065288323 1282884401 0 0 0 0) := by
  unfold ProductNode2112
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode2111Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 223913552 0 0 0 0 0 0 0 1457383017 487737252 1065288323 1282884401 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2112Value
def ProductNode2113 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2112
theorem ProductNode2113Value : ProductNode2113 = (word 1457383018 487737252 1065288323 1282884401 0 0 0 0) := by
  unfold ProductNode2113
  rw [ProductNode2112Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1457383017 487737252 1065288323 1282884401 0 0 0 0 1457383018 487737252 1065288323 1282884401 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2113Value
def ProductNode2114 : WideExact := ProductNode2110 ^ 0
theorem ProductNode2114Value : ProductNode2114 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2114
  rw [ProductNode2110Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2114Value
def ProductNode2115 : WideExact := ProductNode2110 ^ 1
theorem ProductNode2115Value : ProductNode2115 = (word 223913553 0 0 0 0 0 0 0) := by
  unfold ProductNode2115
  have hp := ProductNode2114Value
  change (ProductNode2110) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2110Value] at hp
  rw [ProductNode2110Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 223913553 0 0 0 0 0 0 0 223913553 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2115Value
def ProductNode2116 : WideExact := ProductNode2110 ^ 2
theorem ProductNode2116Value : ProductNode2116 = (word 2132894926 0 0 0 0 0 0 0) := by
  unfold ProductNode2116
  have hp := ProductNode2115Value
  change (ProductNode2110) ^ 1 = (word 223913553 0 0 0 0 0 0 0) at hp
  rw [ProductNode2110Value] at hp
  rw [ProductNode2110Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 223913553 0 0 0 0 0 0 0 223913553 0 0 0 0 0 0 0 2132894926 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2116Value
def ProductNode2117 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2116
theorem ProductNode2117Value : ProductNode2117 = (word 2118306205 0 0 0 0 0 0 0) := by
  unfold ProductNode2117
  rw [ProductNode2116Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 2132894926 0 0 0 0 0 0 0 2118306205 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2117Value
def ProductNode2118 : WideExact := ProductNode2117 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2118Value : ProductNode2118 = (word 2118306204 0 0 0 0 0 0 0) := by
  unfold ProductNode2118
  rw [ProductNode2117Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 2118306204 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2118306205 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2118Value
def ProductNode2119 : WideExact := ProductNode2118 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2119Value : ProductNode2119 = (word 2118306203 0 0 0 0 0 0 0) := by
  unfold ProductNode2119
  rw [ProductNode2118Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 2118306203 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2118306204 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2119Value
def ProductNode2120 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode2119
theorem ProductNode2120Value : ProductNode2120 = (word 626085416 480146912 363389482 1733724545 0 0 0 0) := by
  unfold ProductNode2120
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode2119Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 2118306203 0 0 0 0 0 0 0 626085416 480146912 363389482 1733724545 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2120Value
def ProductNode2121 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2120
theorem ProductNode2121Value : ProductNode2121 = (word 626085417 480146912 363389482 1733724545 0 0 0 0) := by
  unfold ProductNode2121
  rw [ProductNode2120Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 626085416 480146912 363389482 1733724545 0 0 0 0 626085417 480146912 363389482 1733724545 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2121Value
def ProductNode2122 : WideExact := ProductNode2118 ^ 0
theorem ProductNode2122Value : ProductNode2122 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2122
  rw [ProductNode2118Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2122Value
def ProductNode2123 : WideExact := ProductNode2118 ^ 1
theorem ProductNode2123Value : ProductNode2123 = (word 2118306204 0 0 0 0 0 0 0) := by
  unfold ProductNode2123
  have hp := ProductNode2122Value
  change (ProductNode2118) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2118Value] at hp
  rw [ProductNode2118Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2118306204 0 0 0 0 0 0 0 2118306204 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2123Value
def ProductNode2124 : WideExact := ProductNode2118 ^ 2
theorem ProductNode2124Value : ProductNode2124 = (word 532805333 0 0 0 0 0 0 0) := by
  unfold ProductNode2124
  have hp := ProductNode2123Value
  change (ProductNode2118) ^ 1 = (word 2118306204 0 0 0 0 0 0 0) at hp
  rw [ProductNode2118Value] at hp
  rw [ProductNode2118Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 2118306204 0 0 0 0 0 0 0 2118306204 0 0 0 0 0 0 0 532805333 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2124Value
def ProductNode2125 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2124
theorem ProductNode2125Value : ProductNode2125 = (word 1065610666 0 0 0 0 0 0 0) := by
  unfold ProductNode2125
  rw [ProductNode2124Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 532805333 0 0 0 0 0 0 0 1065610666 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2125Value
def ProductNode2126 : WideExact := ProductNode2125 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2126Value : ProductNode2126 = (word 1065610665 0 0 0 0 0 0 0) := by
  unfold ProductNode2126
  rw [ProductNode2125Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1065610665 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1065610666 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2126Value
def ProductNode2127 : WideExact := ProductNode2126 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2127Value : ProductNode2127 = (word 1065610664 0 0 0 0 0 0 0) := by
  unfold ProductNode2127
  rw [ProductNode2126Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1065610664 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1065610665 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2127Value
def ProductNode2128 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode2127
theorem ProductNode2128Value : ProductNode2128 = (word 1224018224 2134241240 365731152 1499037068 0 0 0 0) := by
  unfold ProductNode2128
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode2127Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 1065610664 0 0 0 0 0 0 0 1224018224 2134241240 365731152 1499037068 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2128Value
def ProductNode2129 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2128
theorem ProductNode2129Value : ProductNode2129 = (word 1224018225 2134241240 365731152 1499037068 0 0 0 0) := by
  unfold ProductNode2129
  rw [ProductNode2128Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1224018224 2134241240 365731152 1499037068 0 0 0 0 1224018225 2134241240 365731152 1499037068 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2129Value
def ProductNode2130 : WideExact := ProductNode2126 ^ 0
theorem ProductNode2130Value : ProductNode2130 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2130
  rw [ProductNode2126Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2130Value
def ProductNode2131 : WideExact := ProductNode2126 ^ 1
theorem ProductNode2131Value : ProductNode2131 = (word 1065610665 0 0 0 0 0 0 0) := by
  unfold ProductNode2131
  have hp := ProductNode2130Value
  change (ProductNode2126) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2126Value] at hp
  rw [ProductNode2126Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1065610665 0 0 0 0 0 0 0 1065610665 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2131Value
def ProductNode2132 : WideExact := ProductNode2126 ^ 2
theorem ProductNode2132Value : ProductNode2132 = (word 1696382845 0 0 0 0 0 0 0) := by
  unfold ProductNode2132
  have hp := ProductNode2131Value
  change (ProductNode2126) ^ 1 = (word 1065610665 0 0 0 0 0 0 0) at hp
  rw [ProductNode2126Value] at hp
  rw [ProductNode2126Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1065610665 0 0 0 0 0 0 0 1065610665 0 0 0 0 0 0 0 1696382845 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2132Value
def ProductNode2133 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2132
theorem ProductNode2133Value : ProductNode2133 = (word 1245282043 0 0 0 0 0 0 0) := by
  unfold ProductNode2133
  rw [ProductNode2132Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1696382845 0 0 0 0 0 0 0 1245282043 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2133Value
def ProductNode2134 : WideExact := ProductNode2133 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2134Value : ProductNode2134 = (word 1245282042 0 0 0 0 0 0 0) := by
  unfold ProductNode2134
  rw [ProductNode2133Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1245282042 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1245282043 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2134Value
def ProductNode2135 : WideExact := ProductNode2134 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2135Value : ProductNode2135 = (word 1245282041 0 0 0 0 0 0 0) := by
  unfold ProductNode2135
  rw [ProductNode2134Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1245282041 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1245282042 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2135Value
def ProductNode2136 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode2135
theorem ProductNode2136Value : ProductNode2136 = (word 1219823634 2143653376 1188279084 342761751 0 0 0 0) := by
  unfold ProductNode2136
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode2135Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 1245282041 0 0 0 0 0 0 0 1219823634 2143653376 1188279084 342761751 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2136Value
def ProductNode2137 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2136
theorem ProductNode2137Value : ProductNode2137 = (word 1219823635 2143653376 1188279084 342761751 0 0 0 0) := by
  unfold ProductNode2137
  rw [ProductNode2136Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1219823634 2143653376 1188279084 342761751 0 0 0 0 1219823635 2143653376 1188279084 342761751 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2137Value
def ProductNode2138 : WideExact := ProductNode2134 ^ 0
theorem ProductNode2138Value : ProductNode2138 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2138
  rw [ProductNode2134Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2138Value
def ProductNode2139 : WideExact := ProductNode2134 ^ 1
theorem ProductNode2139Value : ProductNode2139 = (word 1245282042 0 0 0 0 0 0 0) := by
  unfold ProductNode2139
  have hp := ProductNode2138Value
  change (ProductNode2134) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2134Value] at hp
  rw [ProductNode2134Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1245282042 0 0 0 0 0 0 0 1245282042 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2139Value
def ProductNode2140 : WideExact := ProductNode2134 ^ 2
theorem ProductNode2140Value : ProductNode2140 = (word 2103025864 0 0 0 0 0 0 0) := by
  unfold ProductNode2140
  have hp := ProductNode2139Value
  change (ProductNode2134) ^ 1 = (word 1245282042 0 0 0 0 0 0 0) at hp
  rw [ProductNode2134Value] at hp
  rw [ProductNode2134Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1245282042 0 0 0 0 0 0 0 1245282042 0 0 0 0 0 0 0 2103025864 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2140Value
def ProductNode2141 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2140
theorem ProductNode2141Value : ProductNode2141 = (word 2058568081 0 0 0 0 0 0 0) := by
  unfold ProductNode2141
  rw [ProductNode2140Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 2103025864 0 0 0 0 0 0 0 2058568081 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2141Value
def ProductNode2142 : WideExact := ProductNode2141 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2142Value : ProductNode2142 = (word 2058568080 0 0 0 0 0 0 0) := by
  unfold ProductNode2142
  rw [ProductNode2141Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 2058568080 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2058568081 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2142Value
def ProductNode2143 : WideExact := ProductNode2142 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2143Value : ProductNode2143 = (word 2058568079 0 0 0 0 0 0 0) := by
  unfold ProductNode2143
  rw [ProductNode2142Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 2058568079 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2058568080 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2143Value
def ProductNode2144 : WideExact := (LiteralOpeningView.eK Final05Point) * ProductNode2143
theorem ProductNode2144Value : ProductNode2144 = (word 1598666358 1012881067 524833389 1557930245 0 0 0 0) := by
  unfold ProductNode2144
  rw [show (LiteralOpeningView.eK Final05Point) = (word 639854340 1505613629 721457992 715650501 0 0 0 0) from rfl]
  rw [ProductNode2143Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 2058568079 0 0 0 0 0 0 0 1598666358 1012881067 524833389 1557930245 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2144Value
def ProductNode2145 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2144
theorem ProductNode2145Value : ProductNode2145 = (word 1598666359 1012881067 524833389 1557930245 0 0 0 0) := by
  unfold ProductNode2145
  rw [ProductNode2144Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1598666358 1012881067 524833389 1557930245 0 0 0 0 1598666359 1012881067 524833389 1557930245 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2145Value
def ProductNode2146 : WideExact := ProductNode2142 ^ 0
theorem ProductNode2146Value : ProductNode2146 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2146
  rw [ProductNode2142Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2146Value
def ProductNode2147 : WideExact := ProductNode2142 ^ 1
theorem ProductNode2147Value : ProductNode2147 = (word 2058568080 0 0 0 0 0 0 0) := by
  unfold ProductNode2147
  have hp := ProductNode2146Value
  change (ProductNode2142) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2142Value] at hp
  rw [ProductNode2142Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2058568080 0 0 0 0 0 0 0 2058568080 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2147Value
def ProductNode2148 : WideExact := ProductNode2142 ^ 2
theorem ProductNode2148Value : ProductNode2148 = (word 1976115460 0 0 0 0 0 0 0) := by
  unfold ProductNode2148
  have hp := ProductNode2147Value
  change (ProductNode2142) ^ 1 = (word 2058568080 0 0 0 0 0 0 0) at hp
  rw [ProductNode2142Value] at hp
  rw [ProductNode2142Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 2058568080 0 0 0 0 0 0 0 2058568080 0 0 0 0 0 0 0 1976115460 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2148Value
def ProductNode2149 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2148
theorem ProductNode2149Value : ProductNode2149 = (word 1804747273 0 0 0 0 0 0 0) := by
  unfold ProductNode2149
  rw [ProductNode2148Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1976115460 0 0 0 0 0 0 0 1804747273 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2149Value
def ProductNode2150 : WideExact := ProductNode2149 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2150Value : ProductNode2150 = (word 1804747272 0 0 0 0 0 0 0) := by
  unfold ProductNode2150
  rw [ProductNode2149Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1804747272 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1804747273 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2150Value
def ProductNode2151 : WideExact := ProductNode2145 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode2151Value : ProductNode2151 = (word 1598666359 1012881067 524833389 1557930245 0 0 0 0) := by
  unfold ProductNode2151
  rw [ProductNode2145Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode2151Value
def ProductNode2152 : WideExact := ProductNode2137 * ProductNode2151
theorem ProductNode2152Value : ProductNode2152 = (word 2022480228 282682025 1864483023 659288707 0 0 0 0) := by
  unfold ProductNode2152
  rw [ProductNode2137Value,ProductNode2151Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1219823635 2143653376 1188279084 342761751 0 0 0 0 1598666359 1012881067 524833389 1557930245 0 0 0 0 2022480228 282682025 1864483023 659288707 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2152Value
def ProductNode2153 : WideExact := ProductNode2129 * ProductNode2152
theorem ProductNode2153Value : ProductNode2153 = (word 1984291198 568598911 2125313378 474811996 0 0 0 0) := by
  unfold ProductNode2153
  rw [ProductNode2129Value,ProductNode2152Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1224018225 2134241240 365731152 1499037068 0 0 0 0 2022480228 282682025 1864483023 659288707 0 0 0 0 1984291198 568598911 2125313378 474811996 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2153Value
def ProductNode2154 : WideExact := ProductNode2121 * ProductNode2153
theorem ProductNode2154Value : ProductNode2154 = (word 1833723379 887166428 1514241872 378398982 0 0 0 0) := by
  unfold ProductNode2154
  rw [ProductNode2121Value,ProductNode2153Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 626085417 480146912 363389482 1733724545 0 0 0 0 1984291198 568598911 2125313378 474811996 0 0 0 0 1833723379 887166428 1514241872 378398982 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2154Value
def ProductNode2155 : WideExact := ProductNode2113 * ProductNode2154
theorem ProductNode2155Value : ProductNode2155 = (word 1744778907 1316419257 1438396766 1128678562 0 0 0 0) := by
  unfold ProductNode2155
  rw [ProductNode2113Value,ProductNode2154Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1457383018 487737252 1065288323 1282884401 0 0 0 0 1833723379 887166428 1514241872 378398982 0 0 0 0 1744778907 1316419257 1438396766 1128678562 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2155Value
def ProductNode2156 : WideExact := ProductNode2105 * ProductNode2155
theorem ProductNode2156Value : ProductNode2156 = (word 1198429672 1245696850 2066977117 1814923276 0 0 0 0) := by
  unfold ProductNode2156
  rw [ProductNode2105Value,ProductNode2155Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1572386510 884134253 520865351 782305871 0 0 0 0 1744778907 1316419257 1438396766 1128678562 0 0 0 0 1198429672 1245696850 2066977117 1814923276 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2156Value
def ProductNode2157 : WideExact := (word 1880838894 0 0 0 0 0 0 0) ^ 0
theorem ProductNode2157Value : ProductNode2157 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2157
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2157Value
def ProductNode2158 : WideExact := (word 1880838894 0 0 0 0 0 0 0) ^ 1
theorem ProductNode2158Value : ProductNode2158 = (word 1880838894 0 0 0 0 0 0 0) := by
  unfold ProductNode2158
  have hp := ProductNode2157Value
  change ((word 1880838894 0 0 0 0 0 0 0)) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 1880838894 0 0 0 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1880838894 0 0 0 0 0 0 0 1880838894 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2158Value
def ProductNode2159 : WideExact := (word 1880838894 0 0 0 0 0 0 0) ^ 2
theorem ProductNode2159Value : ProductNode2159 = (word 994126906 0 0 0 0 0 0 0) := by
  unfold ProductNode2159
  have hp := ProductNode2158Value
  change ((word 1880838894 0 0 0 0 0 0 0)) ^ 1 = (word 1880838894 0 0 0 0 0 0 0) at hp
  change (word 1880838894 0 0 0 0 0 0 0) ^ 1 = (word 1880838894 0 0 0 0 0 0 0) at hp
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1880838894 0 0 0 0 0 0 0 1880838894 0 0 0 0 0 0 0 994126906 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2159Value
def ProductNode2160 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2159
theorem ProductNode2160Value : ProductNode2160 = (word 1988253812 0 0 0 0 0 0 0) := by
  unfold ProductNode2160
  rw [ProductNode2159Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 994126906 0 0 0 0 0 0 0 1988253812 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2160Value
def ProductNode2161 : WideExact := ProductNode2160 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2161Value : ProductNode2161 = (word 1988253811 0 0 0 0 0 0 0) := by
  unfold ProductNode2161
  rw [ProductNode2160Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1988253811 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1988253812 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2161Value
def ProductNode2162 : WideExact := ProductNode2161 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2162Value : ProductNode2162 = (word 1988253810 0 0 0 0 0 0 0) := by
  unfold ProductNode2162
  rw [ProductNode2161Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1988253810 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1988253811 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2162Value
def ProductNode2163 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode2162
theorem ProductNode2163Value : ProductNode2163 = (word 1868744209 1090592164 733803396 1360848149 0 0 0 0) := by
  unfold ProductNode2163
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode2162Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 1988253810 0 0 0 0 0 0 0 1868744209 1090592164 733803396 1360848149 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2163Value
def ProductNode2164 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2163
theorem ProductNode2164Value : ProductNode2164 = (word 1868744210 1090592164 733803396 1360848149 0 0 0 0) := by
  unfold ProductNode2164
  rw [ProductNode2163Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1868744209 1090592164 733803396 1360848149 0 0 0 0 1868744210 1090592164 733803396 1360848149 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2164Value
def ProductNode2165 : WideExact := ProductNode2161 ^ 0
theorem ProductNode2165Value : ProductNode2165 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2165
  rw [ProductNode2161Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2165Value
def ProductNode2166 : WideExact := ProductNode2161 ^ 1
theorem ProductNode2166Value : ProductNode2166 = (word 1988253811 0 0 0 0 0 0 0) := by
  unfold ProductNode2166
  have hp := ProductNode2165Value
  change (ProductNode2161) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2161Value] at hp
  rw [ProductNode2161Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1988253811 0 0 0 0 0 0 0 1988253811 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2166Value
def ProductNode2167 : WideExact := ProductNode2161 ^ 2
theorem ProductNode2167Value : ProductNode2167 = (word 1695816569 0 0 0 0 0 0 0) := by
  unfold ProductNode2167
  have hp := ProductNode2166Value
  change (ProductNode2161) ^ 1 = (word 1988253811 0 0 0 0 0 0 0) at hp
  rw [ProductNode2161Value] at hp
  rw [ProductNode2161Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1988253811 0 0 0 0 0 0 0 1988253811 0 0 0 0 0 0 0 1695816569 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2167Value
def ProductNode2168 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2167
theorem ProductNode2168Value : ProductNode2168 = (word 1244149491 0 0 0 0 0 0 0) := by
  unfold ProductNode2168
  rw [ProductNode2167Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1695816569 0 0 0 0 0 0 0 1244149491 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2168Value
def ProductNode2169 : WideExact := ProductNode2168 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2169Value : ProductNode2169 = (word 1244149490 0 0 0 0 0 0 0) := by
  unfold ProductNode2169
  rw [ProductNode2168Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1244149490 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1244149491 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2169Value
def ProductNode2170 : WideExact := ProductNode2169 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2170Value : ProductNode2170 = (word 1244149489 0 0 0 0 0 0 0) := by
  unfold ProductNode2170
  rw [ProductNode2169Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1244149489 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1244149490 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2170Value
def ProductNode2171 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode2170
theorem ProductNode2171Value : ProductNode2171 = (word 2117823267 1077027589 1368944402 1515459101 0 0 0 0) := by
  unfold ProductNode2171
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode2170Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 1244149489 0 0 0 0 0 0 0 2117823267 1077027589 1368944402 1515459101 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2171Value
def ProductNode2172 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2171
theorem ProductNode2172Value : ProductNode2172 = (word 2117823268 1077027589 1368944402 1515459101 0 0 0 0) := by
  unfold ProductNode2172
  rw [ProductNode2171Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2117823267 1077027589 1368944402 1515459101 0 0 0 0 2117823268 1077027589 1368944402 1515459101 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2172Value
def ProductNode2173 : WideExact := ProductNode2169 ^ 0
theorem ProductNode2173Value : ProductNode2173 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2173
  rw [ProductNode2169Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2173Value
def ProductNode2174 : WideExact := ProductNode2169 ^ 1
theorem ProductNode2174Value : ProductNode2174 = (word 1244149490 0 0 0 0 0 0 0) := by
  unfold ProductNode2174
  have hp := ProductNode2173Value
  change (ProductNode2169) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2169Value] at hp
  rw [ProductNode2169Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1244149490 0 0 0 0 0 0 0 1244149490 0 0 0 0 0 0 0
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
