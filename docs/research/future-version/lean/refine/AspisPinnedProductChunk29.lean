import AspisPinnedProductChunk28
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1
def ProductNode2175 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode2174
theorem ProductNode2175Value : ProductNode2175 = (word 510063835 516097823 1353377632 84317396 0 0 0 0) := by
  unfold ProductNode2175
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode2174Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 864692184 0 0 0 0 0 0 0 510063835 516097823 1353377632 84317396 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2175Value
def ProductNode2176 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2175
theorem ProductNode2176Value : ProductNode2176 = (word 510063836 516097823 1353377632 84317396 0 0 0 0) := by
  unfold ProductNode2176
  rw [ProductNode2175Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 510063835 516097823 1353377632 84317396 0 0 0 0 510063836 516097823 1353377632 84317396 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2176Value
def ProductNode2177 : WideExact := ProductNode2173 ^ 0
theorem ProductNode2177Value : ProductNode2177 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2177
  rw [ProductNode2173Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2177Value
def ProductNode2178 : WideExact := ProductNode2173 ^ 1
theorem ProductNode2178Value : ProductNode2178 = (word 864692185 0 0 0 0 0 0 0) := by
  unfold ProductNode2178
  have hp := ProductNode2177Value
  change (ProductNode2173) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2173Value] at hp
  rw [ProductNode2173Value]
  exact product_power (word 864692185 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 864692185 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 864692185 0 0 0 0 0 0 0 864692185 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2178Value
def ProductNode2179 : WideExact := ProductNode2173 ^ 2
theorem ProductNode2179Value : ProductNode2179 = (word 115901136 0 0 0 0 0 0 0) := by
  unfold ProductNode2179
  have hp := ProductNode2178Value
  change (ProductNode2173) ^ 1 = (word 864692185 0 0 0 0 0 0 0) at hp
  rw [ProductNode2173Value] at hp
  rw [ProductNode2173Value]
  exact product_power (word 864692185 0 0 0 0 0 0 0) (word 864692185 0 0 0 0 0 0 0) (word 115901136 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 864692185 0 0 0 0 0 0 0 864692185 0 0 0 0 0 0 0 115901136 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2179Value
def ProductNode2180 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2179
theorem ProductNode2180Value : ProductNode2180 = (word 231802272 0 0 0 0 0 0 0) := by
  unfold ProductNode2180
  rw [ProductNode2179Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 115901136 0 0 0 0 0 0 0 231802272 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2180Value
def ProductNode2181 : WideExact := ProductNode2180 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2181Value : ProductNode2181 = (word 231802271 0 0 0 0 0 0 0) := by
  unfold ProductNode2181
  rw [ProductNode2180Value]
  exact product_sub (word 231802272 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 231802271 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 231802271 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 231802272 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2181Value
def ProductNode2182 : WideExact := ProductNode2181 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2182Value : ProductNode2182 = (word 231802270 0 0 0 0 0 0 0) := by
  unfold ProductNode2182
  rw [ProductNode2181Value]
  exact product_sub (word 231802271 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 231802270 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 231802270 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 231802271 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2182Value
def ProductNode2183 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode2182
theorem ProductNode2183Value : ProductNode2183 = (word 391464802 1307197520 484661473 1647904257 0 0 0 0) := by
  unfold ProductNode2183
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode2182Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 231802270 0 0 0 0 0 0 0 391464802 1307197520 484661473 1647904257 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2183Value
def ProductNode2184 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2183
theorem ProductNode2184Value : ProductNode2184 = (word 391464803 1307197520 484661473 1647904257 0 0 0 0) := by
  unfold ProductNode2184
  rw [ProductNode2183Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 391464802 1307197520 484661473 1647904257 0 0 0 0 391464803 1307197520 484661473 1647904257 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2184Value
def ProductNode2185 : WideExact := ProductNode2181 ^ 0
theorem ProductNode2185Value : ProductNode2185 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2185
  rw [ProductNode2181Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2185Value
def ProductNode2186 : WideExact := ProductNode2181 ^ 1
theorem ProductNode2186Value : ProductNode2186 = (word 231802271 0 0 0 0 0 0 0) := by
  unfold ProductNode2186
  have hp := ProductNode2185Value
  change (ProductNode2181) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2181Value] at hp
  rw [ProductNode2181Value]
  exact product_power (word 231802271 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 231802271 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 231802271 0 0 0 0 0 0 0 231802271 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2186Value
def ProductNode2187 : WideExact := ProductNode2181 ^ 2
theorem ProductNode2187Value : ProductNode2187 = (word 1429955385 0 0 0 0 0 0 0) := by
  unfold ProductNode2187
  have hp := ProductNode2186Value
  change (ProductNode2181) ^ 1 = (word 231802271 0 0 0 0 0 0 0) at hp
  rw [ProductNode2181Value] at hp
  rw [ProductNode2181Value]
  exact product_power (word 231802271 0 0 0 0 0 0 0) (word 231802271 0 0 0 0 0 0 0) (word 1429955385 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 231802271 0 0 0 0 0 0 0 231802271 0 0 0 0 0 0 0 1429955385 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2187Value
def ProductNode2188 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2187
theorem ProductNode2188Value : ProductNode2188 = (word 712427123 0 0 0 0 0 0 0) := by
  unfold ProductNode2188
  rw [ProductNode2187Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1429955385 0 0 0 0 0 0 0 712427123 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2188Value
def ProductNode2189 : WideExact := ProductNode2188 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2189Value : ProductNode2189 = (word 712427122 0 0 0 0 0 0 0) := by
  unfold ProductNode2189
  rw [ProductNode2188Value]
  exact product_sub (word 712427123 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 712427122 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 712427122 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 712427123 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2189Value
def ProductNode2190 : WideExact := ProductNode2189 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2190Value : ProductNode2190 = (word 712427121 0 0 0 0 0 0 0) := by
  unfold ProductNode2190
  rw [ProductNode2189Value]
  exact product_sub (word 712427122 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 712427121 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 712427121 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 712427122 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2190Value
def ProductNode2191 : WideExact := (LiteralOpeningView.eK Final05Point) * ProductNode2190
theorem ProductNode2191Value : ProductNode2191 = (word 1741460052 1193853104 782158414 1697549201 0 0 0 0) := by
  unfold ProductNode2191
  rw [show (LiteralOpeningView.eK Final05Point) = (word 639854340 1505613629 721457992 715650501 0 0 0 0) from rfl]
  rw [ProductNode2190Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 712427121 0 0 0 0 0 0 0 1741460052 1193853104 782158414 1697549201 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2191Value
def ProductNode2192 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2191
theorem ProductNode2192Value : ProductNode2192 = (word 1741460053 1193853104 782158414 1697549201 0 0 0 0) := by
  unfold ProductNode2192
  rw [ProductNode2191Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1741460052 1193853104 782158414 1697549201 0 0 0 0 1741460053 1193853104 782158414 1697549201 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2192Value
def ProductNode2193 : WideExact := ProductNode2189 ^ 0
theorem ProductNode2193Value : ProductNode2193 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2193
  rw [ProductNode2189Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2193Value
def ProductNode2194 : WideExact := ProductNode2189 ^ 1
theorem ProductNode2194Value : ProductNode2194 = (word 712427122 0 0 0 0 0 0 0) := by
  unfold ProductNode2194
  have hp := ProductNode2193Value
  change (ProductNode2189) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2189Value] at hp
  rw [ProductNode2189Value]
  exact product_power (word 712427122 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 712427122 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 712427122 0 0 0 0 0 0 0 712427122 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2194Value
def ProductNode2195 : WideExact := ProductNode2189 ^ 2
theorem ProductNode2195Value : ProductNode2195 = (word 16968502 0 0 0 0 0 0 0) := by
  unfold ProductNode2195
  have hp := ProductNode2194Value
  change (ProductNode2189) ^ 1 = (word 712427122 0 0 0 0 0 0 0) at hp
  rw [ProductNode2189Value] at hp
  rw [ProductNode2189Value]
  exact product_power (word 712427122 0 0 0 0 0 0 0) (word 712427122 0 0 0 0 0 0 0) (word 16968502 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 712427122 0 0 0 0 0 0 0 712427122 0 0 0 0 0 0 0 16968502 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2195Value
def ProductNode2196 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2195
theorem ProductNode2196Value : ProductNode2196 = (word 33937004 0 0 0 0 0 0 0) := by
  unfold ProductNode2196
  rw [ProductNode2195Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 16968502 0 0 0 0 0 0 0 33937004 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2196Value
def ProductNode2197 : WideExact := ProductNode2196 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2197Value : ProductNode2197 = (word 33937003 0 0 0 0 0 0 0) := by
  unfold ProductNode2197
  rw [ProductNode2196Value]
  exact product_sub (word 33937004 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 33937003 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 33937003 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 33937004 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2197Value
def ProductNode2198 : WideExact := ProductNode2192 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode2198Value : ProductNode2198 = (word 1741460053 1193853104 782158414 1697549201 0 0 0 0) := by
  unfold ProductNode2198
  rw [ProductNode2192Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode2198Value
def ProductNode2199 : WideExact := ProductNode2184 * ProductNode2198
theorem ProductNode2199Value : ProductNode2199 = (word 969065124 520178889 298227366 388439331 0 0 0 0) := by
  unfold ProductNode2199
  rw [ProductNode2184Value,ProductNode2198Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 391464803 1307197520 484661473 1647904257 0 0 0 0 1741460053 1193853104 782158414 1697549201 0 0 0 0 969065124 520178889 298227366 388439331 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2199Value
def ProductNode2200 : WideExact := ProductNode2176 * ProductNode2199
theorem ProductNode2200Value : ProductNode2200 = (word 1861693584 1412700369 1064237808 409832741 0 0 0 0) := by
  unfold ProductNode2200
  rw [ProductNode2176Value,ProductNode2199Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 510063836 516097823 1353377632 84317396 0 0 0 0 969065124 520178889 298227366 388439331 0 0 0 0 1861693584 1412700369 1064237808 409832741 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2200Value
def ProductNode2201 : WideExact := ProductNode2168 * ProductNode2200
theorem ProductNode2201Value : ProductNode2201 = (word 1134191486 1860141762 237006689 1543868005 0 0 0 0) := by
  unfold ProductNode2201
  rw [ProductNode2168Value,ProductNode2200Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1994370695 674224927 1155390694 1242714201 0 0 0 0 1861693584 1412700369 1064237808 409832741 0 0 0 0 1134191486 1860141762 237006689 1543868005 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2201Value
def ProductNode2202 : WideExact := ProductNode2160 * ProductNode2201
theorem ProductNode2202Value : ProductNode2202 = (word 1343923209 114905902 1399828241 151485750 0 0 0 0) := by
  unfold ProductNode2202
  rw [ProductNode2160Value,ProductNode2201Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2117823268 1077027589 1368944402 1515459101 0 0 0 0 1134191486 1860141762 237006689 1543868005 0 0 0 0 1343923209 114905902 1399828241 151485750 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2202Value
def ProductNode2203 : WideExact := ProductNode2152 * ProductNode2202
theorem ProductNode2203Value : ProductNode2203 = (word 195639806 787921435 459850334 444902321 0 0 0 0) := by
  unfold ProductNode2203
  rw [ProductNode2152Value,ProductNode2202Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1868744210 1090592164 733803396 1360848149 0 0 0 0 1343923209 114905902 1399828241 151485750 0 0 0 0 195639806 787921435 459850334 444902321 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2203Value
def ProductNode2204 : WideExact := (word 367815756 0 0 0 0 0 0 0) ^ 0
theorem ProductNode2204Value : ProductNode2204 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2204
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2204Value
def ProductNode2205 : WideExact := (word 367815756 0 0 0 0 0 0 0) ^ 1
theorem ProductNode2205Value : ProductNode2205 = (word 367815756 0 0 0 0 0 0 0) := by
  unfold ProductNode2205
  have hp := ProductNode2204Value
  change ((word 367815756 0 0 0 0 0 0 0)) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 367815756 0 0 0 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  exact product_power (word 367815756 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 367815756 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 367815756 0 0 0 0 0 0 0 367815756 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2205Value
def ProductNode2206 : WideExact := (word 367815756 0 0 0 0 0 0 0) ^ 2
theorem ProductNode2206Value : ProductNode2206 = (word 1437695688 0 0 0 0 0 0 0) := by
  unfold ProductNode2206
  have hp := ProductNode2205Value
  change ((word 367815756 0 0 0 0 0 0 0)) ^ 1 = (word 367815756 0 0 0 0 0 0 0) at hp
  change (word 367815756 0 0 0 0 0 0 0) ^ 1 = (word 367815756 0 0 0 0 0 0 0) at hp
  exact product_power (word 367815756 0 0 0 0 0 0 0) (word 367815756 0 0 0 0 0 0 0) (word 1437695688 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 367815756 0 0 0 0 0 0 0 367815756 0 0 0 0 0 0 0 1437695688 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2206Value
def ProductNode2207 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2206
theorem ProductNode2207Value : ProductNode2207 = (word 727907729 0 0 0 0 0 0 0) := by
  unfold ProductNode2207
  rw [ProductNode2206Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1437695688 0 0 0 0 0 0 0 727907729 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2207Value
def ProductNode2208 : WideExact := ProductNode2207 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2208Value : ProductNode2208 = (word 727907728 0 0 0 0 0 0 0) := by
  unfold ProductNode2208
  rw [ProductNode2207Value]
  exact product_sub (word 727907729 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 727907728 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 727907728 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 727907729 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2208Value
def ProductNode2209 : WideExact := ProductNode2208 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2209Value : ProductNode2209 = (word 727907727 0 0 0 0 0 0 0) := by
  unfold ProductNode2209
  rw [ProductNode2208Value]
  exact product_sub (word 727907728 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 727907727 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 727907727 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 727907728 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2209Value
def ProductNode2210 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode2209
theorem ProductNode2210Value : ProductNode2210 = (word 1325685046 1348675573 383521467 1967781101 0 0 0 0) := by
  unfold ProductNode2210
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode2209Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 727907727 0 0 0 0 0 0 0 1325685046 1348675573 383521467 1967781101 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2210Value
def ProductNode2211 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2210
theorem ProductNode2211Value : ProductNode2211 = (word 1325685047 1348675573 383521467 1967781101 0 0 0 0) := by
  unfold ProductNode2211
  rw [ProductNode2210Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1325685046 1348675573 383521467 1967781101 0 0 0 0 1325685047 1348675573 383521467 1967781101 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2211Value
def ProductNode2212 : WideExact := ProductNode2208 ^ 0
theorem ProductNode2212Value : ProductNode2212 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2212
  rw [ProductNode2208Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2212Value
def ProductNode2213 : WideExact := ProductNode2208 ^ 1
theorem ProductNode2213Value : ProductNode2213 = (word 727907728 0 0 0 0 0 0 0) := by
  unfold ProductNode2213
  have hp := ProductNode2212Value
  change (ProductNode2208) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2208Value] at hp
  rw [ProductNode2208Value]
  exact product_power (word 727907728 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 727907728 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 727907728 0 0 0 0 0 0 0 727907728 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2213Value
def ProductNode2214 : WideExact := ProductNode2208 ^ 2
theorem ProductNode2214Value : ProductNode2214 = (word 203079659 0 0 0 0 0 0 0) := by
  unfold ProductNode2214
  have hp := ProductNode2213Value
  change (ProductNode2208) ^ 1 = (word 727907728 0 0 0 0 0 0 0) at hp
  rw [ProductNode2208Value] at hp
  rw [ProductNode2208Value]
  exact product_power (word 727907728 0 0 0 0 0 0 0) (word 727907728 0 0 0 0 0 0 0) (word 203079659 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 727907728 0 0 0 0 0 0 0 727907728 0 0 0 0 0 0 0 203079659 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2214Value
def ProductNode2215 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2214
theorem ProductNode2215Value : ProductNode2215 = (word 406159318 0 0 0 0 0 0 0) := by
  unfold ProductNode2215
  rw [ProductNode2214Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 203079659 0 0 0 0 0 0 0 406159318 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2215Value
def ProductNode2216 : WideExact := ProductNode2215 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2216Value : ProductNode2216 = (word 406159317 0 0 0 0 0 0 0) := by
  unfold ProductNode2216
  rw [ProductNode2215Value]
  exact product_sub (word 406159318 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 406159317 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 406159317 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 406159318 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2216Value
def ProductNode2217 : WideExact := ProductNode2216 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2217Value : ProductNode2217 = (word 406159316 0 0 0 0 0 0 0) := by
  unfold ProductNode2217
  rw [ProductNode2216Value]
  exact product_sub (word 406159317 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 406159316 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 406159316 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 406159317 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2217Value
def ProductNode2218 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode2217
theorem ProductNode2218Value : ProductNode2218 = (word 1431803729 101773331 1768224552 1284207919 0 0 0 0) := by
  unfold ProductNode2218
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode2217Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 406159316 0 0 0 0 0 0 0 1431803729 101773331 1768224552 1284207919 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2218Value
def ProductNode2219 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2218
theorem ProductNode2219Value : ProductNode2219 = (word 1431803730 101773331 1768224552 1284207919 0 0 0 0) := by
  unfold ProductNode2219
  rw [ProductNode2218Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1431803729 101773331 1768224552 1284207919 0 0 0 0 1431803730 101773331 1768224552 1284207919 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2219Value
def ProductNode2220 : WideExact := ProductNode2216 ^ 0
theorem ProductNode2220Value : ProductNode2220 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2220
  rw [ProductNode2216Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2220Value
def ProductNode2221 : WideExact := ProductNode2216 ^ 1
theorem ProductNode2221Value : ProductNode2221 = (word 406159317 0 0 0 0 0 0 0) := by
  unfold ProductNode2221
  have hp := ProductNode2220Value
  change (ProductNode2216) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2216Value] at hp
  rw [ProductNode2216Value]
  exact product_power (word 406159317 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 406159317 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 406159317 0 0 0 0 0 0 0 406159317 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2221Value
def ProductNode2222 : WideExact := ProductNode2216 ^ 2
theorem ProductNode2222Value : ProductNode2222 = (word 580595077 0 0 0 0 0 0 0) := by
  unfold ProductNode2222
  have hp := ProductNode2221Value
  change (ProductNode2216) ^ 1 = (word 406159317 0 0 0 0 0 0 0) at hp
  rw [ProductNode2216Value] at hp
  rw [ProductNode2216Value]
  exact product_power (word 406159317 0 0 0 0 0 0 0) (word 406159317 0 0 0 0 0 0 0) (word 580595077 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 406159317 0 0 0 0 0 0 0 406159317 0 0 0 0 0 0 0 580595077 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2222Value
def ProductNode2223 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2222
theorem ProductNode2223Value : ProductNode2223 = (word 1161190154 0 0 0 0 0 0 0) := by
  unfold ProductNode2223
  rw [ProductNode2222Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 580595077 0 0 0 0 0 0 0 1161190154 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2223Value
def ProductNode2224 : WideExact := ProductNode2223 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2224Value : ProductNode2224 = (word 1161190153 0 0 0 0 0 0 0) := by
  unfold ProductNode2224
  rw [ProductNode2223Value]
  exact product_sub (word 1161190154 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1161190153 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1161190153 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1161190154 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2224Value
def ProductNode2225 : WideExact := ProductNode2224 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2225Value : ProductNode2225 = (word 1161190152 0 0 0 0 0 0 0) := by
  unfold ProductNode2225
  rw [ProductNode2224Value]
  exact product_sub (word 1161190153 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1161190152 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1161190152 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1161190153 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2225Value
def ProductNode2226 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode2225
theorem ProductNode2226Value : ProductNode2226 = (word 355481864 1145091554 977161689 2098036267 0 0 0 0) := by
  unfold ProductNode2226
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode2225Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 1161190152 0 0 0 0 0 0 0 355481864 1145091554 977161689 2098036267 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2226Value
def ProductNode2227 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2226
theorem ProductNode2227Value : ProductNode2227 = (word 355481865 1145091554 977161689 2098036267 0 0 0 0) := by
  unfold ProductNode2227
  rw [ProductNode2226Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 355481864 1145091554 977161689 2098036267 0 0 0 0 355481865 1145091554 977161689 2098036267 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2227Value
def ProductNode2228 : WideExact := ProductNode2224 ^ 0
theorem ProductNode2228Value : ProductNode2228 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2228
  rw [ProductNode2224Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2228Value
def ProductNode2229 : WideExact := ProductNode2224 ^ 1
theorem ProductNode2229Value : ProductNode2229 = (word 1161190153 0 0 0 0 0 0 0) := by
  unfold ProductNode2229
  have hp := ProductNode2228Value
  change (ProductNode2224) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2224Value] at hp
  rw [ProductNode2224Value]
  exact product_power (word 1161190153 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1161190153 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1161190153 0 0 0 0 0 0 0 1161190153 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2229Value
def ProductNode2230 : WideExact := ProductNode2224 ^ 2
theorem ProductNode2230Value : ProductNode2230 = (word 127408012 0 0 0 0 0 0 0) := by
  unfold ProductNode2230
  have hp := ProductNode2229Value
  change (ProductNode2224) ^ 1 = (word 1161190153 0 0 0 0 0 0 0) at hp
  rw [ProductNode2224Value] at hp
  rw [ProductNode2224Value]
  exact product_power (word 1161190153 0 0 0 0 0 0 0) (word 1161190153 0 0 0 0 0 0 0) (word 127408012 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1161190153 0 0 0 0 0 0 0 1161190153 0 0 0 0 0 0 0 127408012 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2230Value
def ProductNode2231 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2230
theorem ProductNode2231Value : ProductNode2231 = (word 254816024 0 0 0 0 0 0 0) := by
  unfold ProductNode2231
  rw [ProductNode2230Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 127408012 0 0 0 0 0 0 0 254816024 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2231Value
def ProductNode2232 : WideExact := ProductNode2231 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2232Value : ProductNode2232 = (word 254816023 0 0 0 0 0 0 0) := by
  unfold ProductNode2232
  rw [ProductNode2231Value]
  exact product_sub (word 254816024 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 254816023 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 254816023 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 254816024 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2232Value
def ProductNode2233 : WideExact := ProductNode2232 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2233Value : ProductNode2233 = (word 254816022 0 0 0 0 0 0 0) := by
  unfold ProductNode2233
  rw [ProductNode2232Value]
  exact product_sub (word 254816023 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 254816022 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 254816022 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 254816023 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2233Value
def ProductNode2234 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode2233
theorem ProductNode2234Value : ProductNode2234 = (word 983778285 2070142332 411895509 1377268187 0 0 0 0) := by
  unfold ProductNode2234
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode2233Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 254816022 0 0 0 0 0 0 0 983778285 2070142332 411895509 1377268187 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2234Value
def ProductNode2235 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2234
theorem ProductNode2235Value : ProductNode2235 = (word 983778286 2070142332 411895509 1377268187 0 0 0 0) := by
  unfold ProductNode2235
  rw [ProductNode2234Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 983778285 2070142332 411895509 1377268187 0 0 0 0 983778286 2070142332 411895509 1377268187 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2235Value
def ProductNode2236 : WideExact := ProductNode2232 ^ 0
theorem ProductNode2236Value : ProductNode2236 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2236
  rw [ProductNode2232Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2236Value
def ProductNode2237 : WideExact := ProductNode2232 ^ 1
theorem ProductNode2237Value : ProductNode2237 = (word 254816023 0 0 0 0 0 0 0) := by
  unfold ProductNode2237
  have hp := ProductNode2236Value
  change (ProductNode2232) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2232Value] at hp
  rw [ProductNode2232Value]
  exact product_power (word 254816023 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 254816023 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 254816023 0 0 0 0 0 0 0 254816023 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2237Value
def ProductNode2238 : WideExact := ProductNode2232 ^ 2
theorem ProductNode2238Value : ProductNode2238 = (word 1695994173 0 0 0 0 0 0 0) := by
  unfold ProductNode2238
  have hp := ProductNode2237Value
  change (ProductNode2232) ^ 1 = (word 254816023 0 0 0 0 0 0 0) at hp
  rw [ProductNode2232Value] at hp
  rw [ProductNode2232Value]
  exact product_power (word 254816023 0 0 0 0 0 0 0) (word 254816023 0 0 0 0 0 0 0) (word 1695994173 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 254816023 0 0 0 0 0 0 0 254816023 0 0 0 0 0 0 0 1695994173 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2238Value
def ProductNode2239 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2238
theorem ProductNode2239Value : ProductNode2239 = (word 1244504699 0 0 0 0 0 0 0) := by
  unfold ProductNode2239
  rw [ProductNode2238Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1695994173 0 0 0 0 0 0 0 1244504699 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2239Value
def ProductNode2240 : WideExact := ProductNode2239 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2240Value : ProductNode2240 = (word 1244504698 0 0 0 0 0 0 0) := by
  unfold ProductNode2240
  rw [ProductNode2239Value]
  exact product_sub (word 1244504699 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1244504698 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1244504698 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1244504699 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2240Value
def ProductNode2241 : WideExact := ProductNode2240 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2241Value : ProductNode2241 = (word 1244504697 0 0 0 0 0 0 0) := by
  unfold ProductNode2241
  rw [ProductNode2240Value]
  exact product_sub (word 1244504698 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1244504697 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1244504697 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1244504698 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2241Value
def ProductNode2242 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode2241
theorem ProductNode2242Value : ProductNode2242 = (word 2078594138 141567789 476095978 686898817 0 0 0 0) := by
  unfold ProductNode2242
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode2241Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 1244504697 0 0 0 0 0 0 0 2078594138 141567789 476095978 686898817 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2242Value
def ProductNode2243 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2242
theorem ProductNode2243Value : ProductNode2243 = (word 2078594139 141567789 476095978 686898817 0 0 0 0) := by
  unfold ProductNode2243
  rw [ProductNode2242Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2078594138 141567789 476095978 686898817 0 0 0 0 2078594139 141567789 476095978 686898817 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2243Value
def ProductNode2244 : WideExact := ProductNode2240 ^ 0
theorem ProductNode2244Value : ProductNode2244 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2244
  rw [ProductNode2240Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2244Value
def ProductNode2245 : WideExact := ProductNode2240 ^ 1
theorem ProductNode2245Value : ProductNode2245 = (word 1244504698 0 0 0 0 0 0 0) := by
  unfold ProductNode2245
  have hp := ProductNode2244Value
  change (ProductNode2240) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2240Value] at hp
  rw [ProductNode2240Value]
  exact product_power (word 1244504698 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1244504698 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1244504698 0 0 0 0 0 0 0 1244504698 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2245Value
def ProductNode2246 : WideExact := ProductNode2240 ^ 2
theorem ProductNode2246Value : ProductNode2246 = (word 956266054 0 0 0 0 0 0 0) := by
  unfold ProductNode2246
  have hp := ProductNode2245Value
  change (ProductNode2240) ^ 1 = (word 1244504698 0 0 0 0 0 0 0) at hp
  rw [ProductNode2240Value] at hp
  rw [ProductNode2240Value]
  exact product_power (word 1244504698 0 0 0 0 0 0 0) (word 1244504698 0 0 0 0 0 0 0) (word 956266054 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1244504698 0 0 0 0 0 0 0 1244504698 0 0 0 0 0 0 0 956266054 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2246Value
def ProductNode2247 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2246
theorem ProductNode2247Value : ProductNode2247 = (word 1912532108 0 0 0 0 0 0 0) := by
  unfold ProductNode2247
  rw [ProductNode2246Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 956266054 0 0 0 0 0 0 0 1912532108 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2247Value
def ProductNode2248 : WideExact := ProductNode2247 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2248Value : ProductNode2248 = (word 1912532107 0 0 0 0 0 0 0) := by
  unfold ProductNode2248
  rw [ProductNode2247Value]
  exact product_sub (word 1912532108 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1912532107 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1912532107 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1912532108 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2248Value
def ProductNode2249 : WideExact := ProductNode2248 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2249Value : ProductNode2249 = (word 1912532106 0 0 0 0 0 0 0) := by
  unfold ProductNode2249
  rw [ProductNode2248Value]
  exact product_sub (word 1912532107 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1912532106 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1912532106 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1912532107 0 0 0 0 0 0 0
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
