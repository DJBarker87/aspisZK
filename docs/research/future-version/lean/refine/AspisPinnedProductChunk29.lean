import AspisPinnedProductChunk28
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1
attribute [local irreducible] word
def ProductNode2175 : WideExact := ProductNode2169 ^ 2
theorem ProductNode2175Value : ProductNode2175 = (word 1247906030 0 0 0 0 0 0 0) := by
  unfold ProductNode2175
  have hp := ProductNode2174Value
  change (ProductNode2169) ^ 1 = (word 1244149490 0 0 0 0 0 0 0) at hp
  rw [ProductNode2169Value] at hp
  rw [ProductNode2169Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1244149490 0 0 0 0 0 0 0 1244149490 0 0 0 0 0 0 0 1247906030 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2175Value
def ProductNode2176 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2175
theorem ProductNode2176Value : ProductNode2176 = (word 348328413 0 0 0 0 0 0 0) := by
  unfold ProductNode2176
  rw [ProductNode2175Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1247906030 0 0 0 0 0 0 0 348328413 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2176Value
def ProductNode2177 : WideExact := ProductNode2176 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2177Value : ProductNode2177 = (word 348328412 0 0 0 0 0 0 0) := by
  unfold ProductNode2177
  rw [ProductNode2176Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 348328412 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 348328413 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2177Value
def ProductNode2178 : WideExact := ProductNode2177 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2178Value : ProductNode2178 = (word 348328411 0 0 0 0 0 0 0) := by
  unfold ProductNode2178
  rw [ProductNode2177Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 348328411 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 348328412 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2178Value
def ProductNode2179 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode2178
theorem ProductNode2179Value : ProductNode2179 = (word 1994370694 674224927 1155390694 1242714201 0 0 0 0) := by
  unfold ProductNode2179
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode2178Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 348328411 0 0 0 0 0 0 0 1994370694 674224927 1155390694 1242714201 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2179Value
def ProductNode2180 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2179
theorem ProductNode2180Value : ProductNode2180 = (word 1994370695 674224927 1155390694 1242714201 0 0 0 0) := by
  unfold ProductNode2180
  rw [ProductNode2179Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1994370694 674224927 1155390694 1242714201 0 0 0 0 1994370695 674224927 1155390694 1242714201 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2180Value
def ProductNode2181 : WideExact := ProductNode2177 ^ 0
theorem ProductNode2181Value : ProductNode2181 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2181
  rw [ProductNode2177Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2181Value
def ProductNode2182 : WideExact := ProductNode2177 ^ 1
theorem ProductNode2182Value : ProductNode2182 = (word 348328412 0 0 0 0 0 0 0) := by
  unfold ProductNode2182
  have hp := ProductNode2181Value
  change (ProductNode2177) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2177Value] at hp
  rw [ProductNode2177Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 348328412 0 0 0 0 0 0 0 348328412 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2182Value
def ProductNode2183 : WideExact := ProductNode2177 ^ 2
theorem ProductNode2183Value : ProductNode2183 = (word 432346093 0 0 0 0 0 0 0) := by
  unfold ProductNode2183
  have hp := ProductNode2182Value
  change (ProductNode2177) ^ 1 = (word 348328412 0 0 0 0 0 0 0) at hp
  rw [ProductNode2177Value] at hp
  rw [ProductNode2177Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 348328412 0 0 0 0 0 0 0 348328412 0 0 0 0 0 0 0 432346093 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2183Value
def ProductNode2184 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2183
theorem ProductNode2184Value : ProductNode2184 = (word 864692186 0 0 0 0 0 0 0) := by
  unfold ProductNode2184
  rw [ProductNode2183Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 432346093 0 0 0 0 0 0 0 864692186 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2184Value
def ProductNode2185 : WideExact := ProductNode2184 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2185Value : ProductNode2185 = (word 864692185 0 0 0 0 0 0 0) := by
  unfold ProductNode2185
  rw [ProductNode2184Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 864692185 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 864692186 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2185Value
def ProductNode2186 : WideExact := ProductNode2185 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2186Value : ProductNode2186 = (word 864692184 0 0 0 0 0 0 0) := by
  unfold ProductNode2186
  rw [ProductNode2185Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 864692184 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 864692185 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2186Value
def ProductNode2187 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode2186
theorem ProductNode2187Value : ProductNode2187 = (word 510063835 516097823 1353377632 84317396 0 0 0 0) := by
  unfold ProductNode2187
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode2186Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 864692184 0 0 0 0 0 0 0 510063835 516097823 1353377632 84317396 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2187Value
def ProductNode2188 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2187
theorem ProductNode2188Value : ProductNode2188 = (word 510063836 516097823 1353377632 84317396 0 0 0 0) := by
  unfold ProductNode2188
  rw [ProductNode2187Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 510063835 516097823 1353377632 84317396 0 0 0 0 510063836 516097823 1353377632 84317396 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2188Value
def ProductNode2189 : WideExact := ProductNode2185 ^ 0
theorem ProductNode2189Value : ProductNode2189 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2189
  rw [ProductNode2185Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2189Value
def ProductNode2190 : WideExact := ProductNode2185 ^ 1
theorem ProductNode2190Value : ProductNode2190 = (word 864692185 0 0 0 0 0 0 0) := by
  unfold ProductNode2190
  have hp := ProductNode2189Value
  change (ProductNode2185) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2185Value] at hp
  rw [ProductNode2185Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 864692185 0 0 0 0 0 0 0 864692185 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2190Value
def ProductNode2191 : WideExact := ProductNode2185 ^ 2
theorem ProductNode2191Value : ProductNode2191 = (word 115901136 0 0 0 0 0 0 0) := by
  unfold ProductNode2191
  have hp := ProductNode2190Value
  change (ProductNode2185) ^ 1 = (word 864692185 0 0 0 0 0 0 0) at hp
  rw [ProductNode2185Value] at hp
  rw [ProductNode2185Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 864692185 0 0 0 0 0 0 0 864692185 0 0 0 0 0 0 0 115901136 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2191Value
def ProductNode2192 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2191
theorem ProductNode2192Value : ProductNode2192 = (word 231802272 0 0 0 0 0 0 0) := by
  unfold ProductNode2192
  rw [ProductNode2191Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 115901136 0 0 0 0 0 0 0 231802272 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2192Value
def ProductNode2193 : WideExact := ProductNode2192 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2193Value : ProductNode2193 = (word 231802271 0 0 0 0 0 0 0) := by
  unfold ProductNode2193
  rw [ProductNode2192Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 231802271 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 231802272 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2193Value
def ProductNode2194 : WideExact := ProductNode2193 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2194Value : ProductNode2194 = (word 231802270 0 0 0 0 0 0 0) := by
  unfold ProductNode2194
  rw [ProductNode2193Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 231802270 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 231802271 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2194Value
def ProductNode2195 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode2194
theorem ProductNode2195Value : ProductNode2195 = (word 391464802 1307197520 484661473 1647904257 0 0 0 0) := by
  unfold ProductNode2195
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode2194Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 231802270 0 0 0 0 0 0 0 391464802 1307197520 484661473 1647904257 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2195Value
def ProductNode2196 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2195
theorem ProductNode2196Value : ProductNode2196 = (word 391464803 1307197520 484661473 1647904257 0 0 0 0) := by
  unfold ProductNode2196
  rw [ProductNode2195Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 391464802 1307197520 484661473 1647904257 0 0 0 0 391464803 1307197520 484661473 1647904257 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2196Value
def ProductNode2197 : WideExact := ProductNode2193 ^ 0
theorem ProductNode2197Value : ProductNode2197 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2197
  rw [ProductNode2193Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2197Value
def ProductNode2198 : WideExact := ProductNode2193 ^ 1
theorem ProductNode2198Value : ProductNode2198 = (word 231802271 0 0 0 0 0 0 0) := by
  unfold ProductNode2198
  have hp := ProductNode2197Value
  change (ProductNode2193) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2193Value] at hp
  rw [ProductNode2193Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 231802271 0 0 0 0 0 0 0 231802271 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2198Value
def ProductNode2199 : WideExact := ProductNode2193 ^ 2
theorem ProductNode2199Value : ProductNode2199 = (word 1429955385 0 0 0 0 0 0 0) := by
  unfold ProductNode2199
  have hp := ProductNode2198Value
  change (ProductNode2193) ^ 1 = (word 231802271 0 0 0 0 0 0 0) at hp
  rw [ProductNode2193Value] at hp
  rw [ProductNode2193Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 231802271 0 0 0 0 0 0 0 231802271 0 0 0 0 0 0 0 1429955385 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2199Value
def ProductNode2200 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2199
theorem ProductNode2200Value : ProductNode2200 = (word 712427123 0 0 0 0 0 0 0) := by
  unfold ProductNode2200
  rw [ProductNode2199Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1429955385 0 0 0 0 0 0 0 712427123 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2200Value
def ProductNode2201 : WideExact := ProductNode2200 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2201Value : ProductNode2201 = (word 712427122 0 0 0 0 0 0 0) := by
  unfold ProductNode2201
  rw [ProductNode2200Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 712427122 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 712427123 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2201Value
def ProductNode2202 : WideExact := ProductNode2201 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2202Value : ProductNode2202 = (word 712427121 0 0 0 0 0 0 0) := by
  unfold ProductNode2202
  rw [ProductNode2201Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 712427121 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 712427122 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2202Value
def ProductNode2203 : WideExact := (LiteralOpeningView.eK Final05Point) * ProductNode2202
theorem ProductNode2203Value : ProductNode2203 = (word 1741460052 1193853104 782158414 1697549201 0 0 0 0) := by
  unfold ProductNode2203
  rw [show (LiteralOpeningView.eK Final05Point) = (word 639854340 1505613629 721457992 715650501 0 0 0 0) from rfl]
  rw [ProductNode2202Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 712427121 0 0 0 0 0 0 0 1741460052 1193853104 782158414 1697549201 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2203Value
def ProductNode2204 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2203
theorem ProductNode2204Value : ProductNode2204 = (word 1741460053 1193853104 782158414 1697549201 0 0 0 0) := by
  unfold ProductNode2204
  rw [ProductNode2203Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1741460052 1193853104 782158414 1697549201 0 0 0 0 1741460053 1193853104 782158414 1697549201 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2204Value
def ProductNode2205 : WideExact := ProductNode2201 ^ 0
theorem ProductNode2205Value : ProductNode2205 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2205
  rw [ProductNode2201Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2205Value
def ProductNode2206 : WideExact := ProductNode2201 ^ 1
theorem ProductNode2206Value : ProductNode2206 = (word 712427122 0 0 0 0 0 0 0) := by
  unfold ProductNode2206
  have hp := ProductNode2205Value
  change (ProductNode2201) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2201Value] at hp
  rw [ProductNode2201Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 712427122 0 0 0 0 0 0 0 712427122 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2206Value
def ProductNode2207 : WideExact := ProductNode2201 ^ 2
theorem ProductNode2207Value : ProductNode2207 = (word 16968502 0 0 0 0 0 0 0) := by
  unfold ProductNode2207
  have hp := ProductNode2206Value
  change (ProductNode2201) ^ 1 = (word 712427122 0 0 0 0 0 0 0) at hp
  rw [ProductNode2201Value] at hp
  rw [ProductNode2201Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 712427122 0 0 0 0 0 0 0 712427122 0 0 0 0 0 0 0 16968502 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2207Value
def ProductNode2208 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2207
theorem ProductNode2208Value : ProductNode2208 = (word 33937004 0 0 0 0 0 0 0) := by
  unfold ProductNode2208
  rw [ProductNode2207Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 16968502 0 0 0 0 0 0 0 33937004 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2208Value
def ProductNode2209 : WideExact := ProductNode2208 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2209Value : ProductNode2209 = (word 33937003 0 0 0 0 0 0 0) := by
  unfold ProductNode2209
  rw [ProductNode2208Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 33937003 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 33937004 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2209Value
def ProductNode2210 : WideExact := ProductNode2204 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode2210Value : ProductNode2210 = (word 1741460053 1193853104 782158414 1697549201 0 0 0 0) := by
  unfold ProductNode2210
  rw [ProductNode2204Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode2210Value
def ProductNode2211 : WideExact := ProductNode2196 * ProductNode2210
theorem ProductNode2211Value : ProductNode2211 = (word 969065124 520178889 298227366 388439331 0 0 0 0) := by
  unfold ProductNode2211
  rw [ProductNode2196Value,ProductNode2210Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 391464803 1307197520 484661473 1647904257 0 0 0 0 1741460053 1193853104 782158414 1697549201 0 0 0 0 969065124 520178889 298227366 388439331 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2211Value
def ProductNode2212 : WideExact := ProductNode2188 * ProductNode2211
theorem ProductNode2212Value : ProductNode2212 = (word 1861693584 1412700369 1064237808 409832741 0 0 0 0) := by
  unfold ProductNode2212
  rw [ProductNode2188Value,ProductNode2211Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 510063836 516097823 1353377632 84317396 0 0 0 0 969065124 520178889 298227366 388439331 0 0 0 0 1861693584 1412700369 1064237808 409832741 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2212Value
def ProductNode2213 : WideExact := ProductNode2180 * ProductNode2212
theorem ProductNode2213Value : ProductNode2213 = (word 1134191486 1860141762 237006689 1543868005 0 0 0 0) := by
  unfold ProductNode2213
  rw [ProductNode2180Value,ProductNode2212Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1994370695 674224927 1155390694 1242714201 0 0 0 0 1861693584 1412700369 1064237808 409832741 0 0 0 0 1134191486 1860141762 237006689 1543868005 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2213Value
def ProductNode2214 : WideExact := ProductNode2172 * ProductNode2213
theorem ProductNode2214Value : ProductNode2214 = (word 1343923209 114905902 1399828241 151485750 0 0 0 0) := by
  unfold ProductNode2214
  rw [ProductNode2172Value,ProductNode2213Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2117823268 1077027589 1368944402 1515459101 0 0 0 0 1134191486 1860141762 237006689 1543868005 0 0 0 0 1343923209 114905902 1399828241 151485750 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2214Value
def ProductNode2215 : WideExact := ProductNode2164 * ProductNode2214
theorem ProductNode2215Value : ProductNode2215 = (word 195639806 787921435 459850334 444902321 0 0 0 0) := by
  unfold ProductNode2215
  rw [ProductNode2164Value,ProductNode2214Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1868744210 1090592164 733803396 1360848149 0 0 0 0 1343923209 114905902 1399828241 151485750 0 0 0 0 195639806 787921435 459850334 444902321 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2215Value
def ProductNode2216 : WideExact := (word 367815756 0 0 0 0 0 0 0) ^ 0
theorem ProductNode2216Value : ProductNode2216 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2216
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2216Value
def ProductNode2217 : WideExact := (word 367815756 0 0 0 0 0 0 0) ^ 1
theorem ProductNode2217Value : ProductNode2217 = (word 367815756 0 0 0 0 0 0 0) := by
  unfold ProductNode2217
  have hp := ProductNode2216Value
  change ((word 367815756 0 0 0 0 0 0 0)) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 367815756 0 0 0 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 367815756 0 0 0 0 0 0 0 367815756 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2217Value
def ProductNode2218 : WideExact := (word 367815756 0 0 0 0 0 0 0) ^ 2
theorem ProductNode2218Value : ProductNode2218 = (word 1437695688 0 0 0 0 0 0 0) := by
  unfold ProductNode2218
  have hp := ProductNode2217Value
  change ((word 367815756 0 0 0 0 0 0 0)) ^ 1 = (word 367815756 0 0 0 0 0 0 0) at hp
  change (word 367815756 0 0 0 0 0 0 0) ^ 1 = (word 367815756 0 0 0 0 0 0 0) at hp
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 367815756 0 0 0 0 0 0 0 367815756 0 0 0 0 0 0 0 1437695688 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2218Value
def ProductNode2219 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2218
theorem ProductNode2219Value : ProductNode2219 = (word 727907729 0 0 0 0 0 0 0) := by
  unfold ProductNode2219
  rw [ProductNode2218Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1437695688 0 0 0 0 0 0 0 727907729 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2219Value
def ProductNode2220 : WideExact := ProductNode2219 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2220Value : ProductNode2220 = (word 727907728 0 0 0 0 0 0 0) := by
  unfold ProductNode2220
  rw [ProductNode2219Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 727907728 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 727907729 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2220Value
def ProductNode2221 : WideExact := ProductNode2220 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2221Value : ProductNode2221 = (word 727907727 0 0 0 0 0 0 0) := by
  unfold ProductNode2221
  rw [ProductNode2220Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 727907727 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 727907728 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2221Value
def ProductNode2222 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode2221
theorem ProductNode2222Value : ProductNode2222 = (word 1325685046 1348675573 383521467 1967781101 0 0 0 0) := by
  unfold ProductNode2222
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode2221Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 727907727 0 0 0 0 0 0 0 1325685046 1348675573 383521467 1967781101 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2222Value
def ProductNode2223 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2222
theorem ProductNode2223Value : ProductNode2223 = (word 1325685047 1348675573 383521467 1967781101 0 0 0 0) := by
  unfold ProductNode2223
  rw [ProductNode2222Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1325685046 1348675573 383521467 1967781101 0 0 0 0 1325685047 1348675573 383521467 1967781101 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2223Value
def ProductNode2224 : WideExact := ProductNode2220 ^ 0
theorem ProductNode2224Value : ProductNode2224 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2224
  rw [ProductNode2220Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2224Value
def ProductNode2225 : WideExact := ProductNode2220 ^ 1
theorem ProductNode2225Value : ProductNode2225 = (word 727907728 0 0 0 0 0 0 0) := by
  unfold ProductNode2225
  have hp := ProductNode2224Value
  change (ProductNode2220) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2220Value] at hp
  rw [ProductNode2220Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 727907728 0 0 0 0 0 0 0 727907728 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2225Value
def ProductNode2226 : WideExact := ProductNode2220 ^ 2
theorem ProductNode2226Value : ProductNode2226 = (word 203079659 0 0 0 0 0 0 0) := by
  unfold ProductNode2226
  have hp := ProductNode2225Value
  change (ProductNode2220) ^ 1 = (word 727907728 0 0 0 0 0 0 0) at hp
  rw [ProductNode2220Value] at hp
  rw [ProductNode2220Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 727907728 0 0 0 0 0 0 0 727907728 0 0 0 0 0 0 0 203079659 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2226Value
def ProductNode2227 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2226
theorem ProductNode2227Value : ProductNode2227 = (word 406159318 0 0 0 0 0 0 0) := by
  unfold ProductNode2227
  rw [ProductNode2226Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 203079659 0 0 0 0 0 0 0 406159318 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2227Value
def ProductNode2228 : WideExact := ProductNode2227 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2228Value : ProductNode2228 = (word 406159317 0 0 0 0 0 0 0) := by
  unfold ProductNode2228
  rw [ProductNode2227Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 406159317 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 406159318 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2228Value
def ProductNode2229 : WideExact := ProductNode2228 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2229Value : ProductNode2229 = (word 406159316 0 0 0 0 0 0 0) := by
  unfold ProductNode2229
  rw [ProductNode2228Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 406159316 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 406159317 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2229Value
def ProductNode2230 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode2229
theorem ProductNode2230Value : ProductNode2230 = (word 1431803729 101773331 1768224552 1284207919 0 0 0 0) := by
  unfold ProductNode2230
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode2229Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 406159316 0 0 0 0 0 0 0 1431803729 101773331 1768224552 1284207919 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2230Value
def ProductNode2231 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2230
theorem ProductNode2231Value : ProductNode2231 = (word 1431803730 101773331 1768224552 1284207919 0 0 0 0) := by
  unfold ProductNode2231
  rw [ProductNode2230Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1431803729 101773331 1768224552 1284207919 0 0 0 0 1431803730 101773331 1768224552 1284207919 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2231Value
def ProductNode2232 : WideExact := ProductNode2228 ^ 0
theorem ProductNode2232Value : ProductNode2232 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2232
  rw [ProductNode2228Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2232Value
def ProductNode2233 : WideExact := ProductNode2228 ^ 1
theorem ProductNode2233Value : ProductNode2233 = (word 406159317 0 0 0 0 0 0 0) := by
  unfold ProductNode2233
  have hp := ProductNode2232Value
  change (ProductNode2228) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2228Value] at hp
  rw [ProductNode2228Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 406159317 0 0 0 0 0 0 0 406159317 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2233Value
def ProductNode2234 : WideExact := ProductNode2228 ^ 2
theorem ProductNode2234Value : ProductNode2234 = (word 580595077 0 0 0 0 0 0 0) := by
  unfold ProductNode2234
  have hp := ProductNode2233Value
  change (ProductNode2228) ^ 1 = (word 406159317 0 0 0 0 0 0 0) at hp
  rw [ProductNode2228Value] at hp
  rw [ProductNode2228Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 406159317 0 0 0 0 0 0 0 406159317 0 0 0 0 0 0 0 580595077 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2234Value
def ProductNode2235 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2234
theorem ProductNode2235Value : ProductNode2235 = (word 1161190154 0 0 0 0 0 0 0) := by
  unfold ProductNode2235
  rw [ProductNode2234Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 580595077 0 0 0 0 0 0 0 1161190154 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2235Value
def ProductNode2236 : WideExact := ProductNode2235 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2236Value : ProductNode2236 = (word 1161190153 0 0 0 0 0 0 0) := by
  unfold ProductNode2236
  rw [ProductNode2235Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1161190153 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1161190154 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2236Value
def ProductNode2237 : WideExact := ProductNode2236 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2237Value : ProductNode2237 = (word 1161190152 0 0 0 0 0 0 0) := by
  unfold ProductNode2237
  rw [ProductNode2236Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1161190152 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1161190153 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2237Value
def ProductNode2238 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode2237
theorem ProductNode2238Value : ProductNode2238 = (word 355481864 1145091554 977161689 2098036267 0 0 0 0) := by
  unfold ProductNode2238
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode2237Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 1161190152 0 0 0 0 0 0 0 355481864 1145091554 977161689 2098036267 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2238Value
def ProductNode2239 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2238
theorem ProductNode2239Value : ProductNode2239 = (word 355481865 1145091554 977161689 2098036267 0 0 0 0) := by
  unfold ProductNode2239
  rw [ProductNode2238Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 355481864 1145091554 977161689 2098036267 0 0 0 0 355481865 1145091554 977161689 2098036267 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2239Value
def ProductNode2240 : WideExact := ProductNode2236 ^ 0
theorem ProductNode2240Value : ProductNode2240 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2240
  rw [ProductNode2236Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2240Value
def ProductNode2241 : WideExact := ProductNode2236 ^ 1
theorem ProductNode2241Value : ProductNode2241 = (word 1161190153 0 0 0 0 0 0 0) := by
  unfold ProductNode2241
  have hp := ProductNode2240Value
  change (ProductNode2236) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2236Value] at hp
  rw [ProductNode2236Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1161190153 0 0 0 0 0 0 0 1161190153 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2241Value
def ProductNode2242 : WideExact := ProductNode2236 ^ 2
theorem ProductNode2242Value : ProductNode2242 = (word 127408012 0 0 0 0 0 0 0) := by
  unfold ProductNode2242
  have hp := ProductNode2241Value
  change (ProductNode2236) ^ 1 = (word 1161190153 0 0 0 0 0 0 0) at hp
  rw [ProductNode2236Value] at hp
  rw [ProductNode2236Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1161190153 0 0 0 0 0 0 0 1161190153 0 0 0 0 0 0 0 127408012 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2242Value
def ProductNode2243 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2242
theorem ProductNode2243Value : ProductNode2243 = (word 254816024 0 0 0 0 0 0 0) := by
  unfold ProductNode2243
  rw [ProductNode2242Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 127408012 0 0 0 0 0 0 0 254816024 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2243Value
def ProductNode2244 : WideExact := ProductNode2243 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2244Value : ProductNode2244 = (word 254816023 0 0 0 0 0 0 0) := by
  unfold ProductNode2244
  rw [ProductNode2243Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 254816023 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 254816024 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2244Value
def ProductNode2245 : WideExact := ProductNode2244 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2245Value : ProductNode2245 = (word 254816022 0 0 0 0 0 0 0) := by
  unfold ProductNode2245
  rw [ProductNode2244Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 254816022 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 254816023 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2245Value
def ProductNode2246 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode2245
theorem ProductNode2246Value : ProductNode2246 = (word 983778285 2070142332 411895509 1377268187 0 0 0 0) := by
  unfold ProductNode2246
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode2245Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 254816022 0 0 0 0 0 0 0 983778285 2070142332 411895509 1377268187 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2246Value
def ProductNode2247 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2246
theorem ProductNode2247Value : ProductNode2247 = (word 983778286 2070142332 411895509 1377268187 0 0 0 0) := by
  unfold ProductNode2247
  rw [ProductNode2246Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 983778285 2070142332 411895509 1377268187 0 0 0 0 983778286 2070142332 411895509 1377268187 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2247Value
def ProductNode2248 : WideExact := ProductNode2244 ^ 0
theorem ProductNode2248Value : ProductNode2248 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2248
  rw [ProductNode2244Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2248Value
def ProductNode2249 : WideExact := ProductNode2244 ^ 1
theorem ProductNode2249Value : ProductNode2249 = (word 254816023 0 0 0 0 0 0 0) := by
  unfold ProductNode2249
  have hp := ProductNode2248Value
  change (ProductNode2244) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2244Value] at hp
  rw [ProductNode2244Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 254816023 0 0 0 0 0 0 0 254816023 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2249Value
end AspisRefine.PinnedArithmetic
