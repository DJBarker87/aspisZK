import AspisPinnedProductChunk01
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1
def ProductNode0150 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0149
theorem ProductNode0150Value : ProductNode0150 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0150
  rw [ProductNode0149Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0150Value
def ProductNode0151 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0150
theorem ProductNode0151Value : ProductNode0151 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0151
  rw [ProductNode0150Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0151Value
def ProductNode0152 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0151
theorem ProductNode0152Value : ProductNode0152 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0152
  rw [ProductNode0151Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0152Value
def ProductNode0153 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0152
theorem ProductNode0153Value : ProductNode0153 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0153
  rw [ProductNode0152Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0153Value
def ProductNode0154 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0153
theorem ProductNode0154Value : ProductNode0154 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0154
  rw [ProductNode0153Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0154Value
def ProductNode0155 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0154
theorem ProductNode0155Value : ProductNode0155 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0155
  rw [ProductNode0154Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0155Value
def ProductNode0156 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0155
theorem ProductNode0156Value : ProductNode0156 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0156
  rw [ProductNode0155Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0156Value
def ProductNode0157 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0156
theorem ProductNode0157Value : ProductNode0157 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0157
  rw [ProductNode0156Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0157Value
def ProductNode0158 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0157
theorem ProductNode0158Value : ProductNode0158 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0158
  rw [ProductNode0157Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0158Value
def ProductNode0159 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0158
theorem ProductNode0159Value : ProductNode0159 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0159
  rw [ProductNode0158Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0159Value
def ProductNode0160 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0159
theorem ProductNode0160Value : ProductNode0160 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0160
  rw [ProductNode0159Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0160Value
def ProductNode0161 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0160
theorem ProductNode0161Value : ProductNode0161 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0161
  rw [ProductNode0160Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0161Value
def ProductNode0162 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0161
theorem ProductNode0162Value : ProductNode0162 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0162
  rw [ProductNode0161Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0162Value
def ProductNode0163 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0162
theorem ProductNode0163Value : ProductNode0163 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0163
  rw [ProductNode0162Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0163Value
def ProductNode0164 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0163
theorem ProductNode0164Value : ProductNode0164 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0164
  rw [ProductNode0163Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0164Value
def ProductNode0165 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0164
theorem ProductNode0165Value : ProductNode0165 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0165
  rw [ProductNode0164Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0165Value
def ProductNode0166 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0165
theorem ProductNode0166Value : ProductNode0166 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0166
  rw [ProductNode0165Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0166Value
def ProductNode0167 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0166
theorem ProductNode0167Value : ProductNode0167 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0167
  rw [ProductNode0166Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0167Value
def ProductNode0168 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0167
theorem ProductNode0168Value : ProductNode0168 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0168
  rw [ProductNode0167Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0168Value
def ProductNode0169 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0168
theorem ProductNode0169Value : ProductNode0169 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0169
  rw [ProductNode0168Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0169Value
def ProductNode0170 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0169
theorem ProductNode0170Value : ProductNode0170 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0170
  rw [ProductNode0169Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0170Value
def ProductNode0171 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0170
theorem ProductNode0171Value : ProductNode0171 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0171
  rw [ProductNode0170Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0171Value
def ProductNode0172 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0171
theorem ProductNode0172Value : ProductNode0172 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0172
  rw [ProductNode0171Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0172Value
def ProductNode0173 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0172
theorem ProductNode0173Value : ProductNode0173 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0173
  rw [ProductNode0172Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0173Value
def ProductNode0174 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0173
theorem ProductNode0174Value : ProductNode0174 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0174
  rw [ProductNode0173Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0174Value
def ProductNode0175 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0174
theorem ProductNode0175Value : ProductNode0175 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0175
  rw [ProductNode0174Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0175Value
def ProductNode0176 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0175
theorem ProductNode0176Value : ProductNode0176 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0176
  rw [ProductNode0175Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0176Value
def ProductNode0177 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0176
theorem ProductNode0177Value : ProductNode0177 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0177
  rw [ProductNode0176Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0177Value
def ProductNode0178 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0177
theorem ProductNode0178Value : ProductNode0178 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0178
  rw [ProductNode0177Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0178Value
def ProductNode0179 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0178
theorem ProductNode0179Value : ProductNode0179 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0179
  rw [ProductNode0178Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0179Value
def ProductNode0180 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0179
theorem ProductNode0180Value : ProductNode0180 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0180
  rw [ProductNode0179Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0180Value
def ProductNode0181 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0180
theorem ProductNode0181Value : ProductNode0181 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0181
  rw [ProductNode0180Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0181Value
def ProductNode0182 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0181
theorem ProductNode0182Value : ProductNode0182 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0182
  rw [ProductNode0181Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0182Value
def ProductNode0183 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0182
theorem ProductNode0183Value : ProductNode0183 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0183
  rw [ProductNode0182Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0183Value
def ProductNode0184 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0183
theorem ProductNode0184Value : ProductNode0184 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0184
  rw [ProductNode0183Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0184Value
def ProductNode0185 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0184
theorem ProductNode0185Value : ProductNode0185 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0185
  rw [ProductNode0184Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0185Value
def ProductNode0186 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0185
theorem ProductNode0186Value : ProductNode0186 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0186
  rw [ProductNode0185Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0186Value
def ProductNode0187 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0186
theorem ProductNode0187Value : ProductNode0187 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0187
  rw [ProductNode0186Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0187Value
def ProductNode0188 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0187
theorem ProductNode0188Value : ProductNode0188 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0188
  rw [ProductNode0187Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0188Value
def ProductNode0189 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0188
theorem ProductNode0189Value : ProductNode0189 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0189
  rw [ProductNode0188Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0189Value
def ProductNode0190 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0189
theorem ProductNode0190Value : ProductNode0190 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0190
  rw [ProductNode0189Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0190Value
def ProductNode0191 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0190
theorem ProductNode0191Value : ProductNode0191 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0191
  rw [ProductNode0190Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0191Value
def ProductNode0192 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0191
theorem ProductNode0192Value : ProductNode0192 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0192
  rw [ProductNode0191Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0192Value
def ProductNode0193 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0192
theorem ProductNode0193Value : ProductNode0193 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0193
  rw [ProductNode0192Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0193Value
def ProductNode0194 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0193
theorem ProductNode0194Value : ProductNode0194 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0194
  rw [ProductNode0193Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0194Value
def ProductNode0195 : WideExact := ProductNode0011 + ProductNode0194
theorem ProductNode0195Value : ProductNode0195 = (word 396628116 768192427 1939524855 207445053 0 0 0 0) := by
  unfold ProductNode0195
  rw [ProductNode0011Value,ProductNode0194Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0195Value
def ProductNode0196 : WideExact := ProductNode0012 + ProductNode0193
theorem ProductNode0196Value : ProductNode0196 = (word 1041011887 1924818691 1367256785 504967018 0 0 0 0) := by
  unfold ProductNode0196
  rw [ProductNode0012Value,ProductNode0193Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0196Value
def ProductNode0197 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0196
theorem ProductNode0197Value : ProductNode0197 = (word 1041011887 1924818691 1367256785 504967018 0 0 0 0) := by
  unfold ProductNode0197
  rw [ProductNode0196Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0197Value
def ProductNode0198 : WideExact := ProductNode0108 + ProductNode0144
theorem ProductNode0198Value : ProductNode0198 = (word 445489848 191477991 1493579520 2070590542 0 0 0 0) := by
  unfold ProductNode0198
  rw [ProductNode0108Value,ProductNode0144Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0198Value
def ProductNode0199 : WideExact := ProductNode0106 + ProductNode0198
theorem ProductNode0199Value : ProductNode0199 = (word 1671803456 244658820 338659647 1998741481 0 0 0 0) := by
  unfold ProductNode0199
  rw [ProductNode0106Value,ProductNode0198Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1226313608 53180829 992563774 2075634586 0 0 0 0 1 0 0 0 0 0 0 0 445489848 191477991 1493579520 2070590542 0 0 0 0 1671803456 244658820 338659647 1998741481 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0199Value
def ProductNode0200 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0199
theorem ProductNode0200Value : ProductNode0200 = (word 1671803456 244658820 338659647 1998741481 0 0 0 0) := by
  unfold ProductNode0200
  rw [ProductNode0199Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0200Value
def ProductNode0201 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0200
theorem ProductNode0201Value : ProductNode0201 = (word 1671803456 244658820 338659647 1998741481 0 0 0 0) := by
  unfold ProductNode0201
  rw [ProductNode0200Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0201Value
def ProductNode0202 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0201
theorem ProductNode0202Value : ProductNode0202 = (word 1671803456 244658820 338659647 1998741481 0 0 0 0) := by
  unfold ProductNode0202
  rw [ProductNode0201Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0202Value
def ProductNode0203 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0202
theorem ProductNode0203Value : ProductNode0203 = (word 1671803456 244658820 338659647 1998741481 0 0 0 0) := by
  unfold ProductNode0203
  rw [ProductNode0202Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0203Value
def ProductNode0204 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0203
theorem ProductNode0204Value : ProductNode0204 = (word 1671803456 244658820 338659647 1998741481 0 0 0 0) := by
  unfold ProductNode0204
  rw [ProductNode0203Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0204Value
def ProductNode0205 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0204
theorem ProductNode0205Value : ProductNode0205 = (word 1671803456 244658820 338659647 1998741481 0 0 0 0) := by
  unfold ProductNode0205
  rw [ProductNode0204Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0205Value
def ProductNode0206 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0205
theorem ProductNode0206Value : ProductNode0206 = (word 1671803456 244658820 338659647 1998741481 0 0 0 0) := by
  unfold ProductNode0206
  rw [ProductNode0205Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0206Value
def ProductNode0207 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0206
theorem ProductNode0207Value : ProductNode0207 = (word 1671803456 244658820 338659647 1998741481 0 0 0 0) := by
  unfold ProductNode0207
  rw [ProductNode0206Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0207Value
def ProductNode0208 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0207
theorem ProductNode0208Value : ProductNode0208 = (word 1671803456 244658820 338659647 1998741481 0 0 0 0) := by
  unfold ProductNode0208
  rw [ProductNode0207Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0208Value
def ProductNode0209 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0208
theorem ProductNode0209Value : ProductNode0209 = (word 1671803456 244658820 338659647 1998741481 0 0 0 0) := by
  unfold ProductNode0209
  rw [ProductNode0208Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0209Value
def ProductNode0210 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0209
theorem ProductNode0210Value : ProductNode0210 = (word 1671803456 244658820 338659647 1998741481 0 0 0 0) := by
  unfold ProductNode0210
  rw [ProductNode0209Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0210Value
def ProductNode0211 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0210
theorem ProductNode0211Value : ProductNode0211 = (word 1671803456 244658820 338659647 1998741481 0 0 0 0) := by
  unfold ProductNode0211
  rw [ProductNode0210Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0211Value
def ProductNode0212 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0211
theorem ProductNode0212Value : ProductNode0212 = (word 1671803456 244658820 338659647 1998741481 0 0 0 0) := by
  unfold ProductNode0212
  rw [ProductNode0211Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0212Value
def ProductNode0213 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0212
theorem ProductNode0213Value : ProductNode0213 = (word 1671803456 244658820 338659647 1998741481 0 0 0 0) := by
  unfold ProductNode0213
  rw [ProductNode0212Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0213Value
def ProductNode0214 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0213
theorem ProductNode0214Value : ProductNode0214 = (word 1671803456 244658820 338659647 1998741481 0 0 0 0) := by
  unfold ProductNode0214
  rw [ProductNode0213Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0214Value
def ProductNode0215 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0214
theorem ProductNode0215Value : ProductNode0215 = (word 1671803456 244658820 338659647 1998741481 0 0 0 0) := by
  unfold ProductNode0215
  rw [ProductNode0214Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0215Value
def ProductNode0216 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0215
theorem ProductNode0216Value : ProductNode0216 = (word 1671803456 244658820 338659647 1998741481 0 0 0 0) := by
  unfold ProductNode0216
  rw [ProductNode0215Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0216Value
def ProductNode0217 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0216
theorem ProductNode0217Value : ProductNode0217 = (word 1671803456 244658820 338659647 1998741481 0 0 0 0) := by
  unfold ProductNode0217
  rw [ProductNode0216Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0217Value
def ProductNode0218 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0217
theorem ProductNode0218Value : ProductNode0218 = (word 1671803456 244658820 338659647 1998741481 0 0 0 0) := by
  unfold ProductNode0218
  rw [ProductNode0217Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0218Value
def ProductNode0219 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0218
theorem ProductNode0219Value : ProductNode0219 = (word 1671803456 244658820 338659647 1998741481 0 0 0 0) := by
  unfold ProductNode0219
  rw [ProductNode0218Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0219Value
def ProductNode0220 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0219
theorem ProductNode0220Value : ProductNode0220 = (word 1671803456 244658820 338659647 1998741481 0 0 0 0) := by
  unfold ProductNode0220
  rw [ProductNode0219Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0220Value
def ProductNode0221 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0220
theorem ProductNode0221Value : ProductNode0221 = (word 1671803456 244658820 338659647 1998741481 0 0 0 0) := by
  unfold ProductNode0221
  rw [ProductNode0220Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0221Value
def ProductNode0222 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0221
theorem ProductNode0222Value : ProductNode0222 = (word 1671803456 244658820 338659647 1998741481 0 0 0 0) := by
  unfold ProductNode0222
  rw [ProductNode0221Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0222Value
def ProductNode0223 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0222
theorem ProductNode0223Value : ProductNode0223 = (word 1671803456 244658820 338659647 1998741481 0 0 0 0) := by
  unfold ProductNode0223
  rw [ProductNode0222Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0223Value
def ProductNode0224 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0223
theorem ProductNode0224Value : ProductNode0224 = (word 1671803456 244658820 338659647 1998741481 0 0 0 0) := by
  unfold ProductNode0224
  rw [ProductNode0223Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0224Value
end AspisRefine.PinnedArithmetic
