import AspisPinnedProductChunk14
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1
def ProductNode1125 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1124
theorem ProductNode1125Value : ProductNode1125 = (word 1798901933 1298761806 981246890 1525102094 0 0 0 0) := by
  unfold ProductNode1125
  rw [ProductNode1124Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1973192790 649380903 490623445 762551047 0 0 0 0 1798901933 1298761806 981246890 1525102094 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1125Value
def ProductNode1126 : WideExact := ProductNode1125 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1126Value : ProductNode1126 = (word 1798901932 1298761806 981246890 1525102094 0 0 0 0) := by
  unfold ProductNode1126
  rw [ProductNode1125Value]
  exact product_sub (word 1798901933 1298761806 981246890 1525102094 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1798901932 1298761806 981246890 1525102094 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1798901932 1298761806 981246890 1525102094 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1798901933 1298761806 981246890 1525102094 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1126Value
def ProductNode1127 : WideExact := ProductNode1126 ^ 0
theorem ProductNode1127Value : ProductNode1127 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1127
  rw [ProductNode1126Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1127Value
def ProductNode1128 : WideExact := ProductNode1126 ^ 1
theorem ProductNode1128Value : ProductNode1128 = (word 1798901932 1298761806 981246890 1525102094 0 0 0 0) := by
  unfold ProductNode1128
  have hp := ProductNode1127Value
  change (ProductNode1126) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1126Value] at hp
  rw [ProductNode1126Value]
  exact product_power (word 1798901932 1298761806 981246890 1525102094 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1798901932 1298761806 981246890 1525102094 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1798901932 1298761806 981246890 1525102094 0 0 0 0 1798901932 1298761806 981246890 1525102094 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1128Value
def ProductNode1129 : WideExact := ProductNode1126 ^ 2
theorem ProductNode1129Value : ProductNode1129 = (word 1999656549 1798138634 1272828366 1241825368 0 0 0 0) := by
  unfold ProductNode1129
  have hp := ProductNode1128Value
  change (ProductNode1126) ^ 1 = (word 1798901932 1298761806 981246890 1525102094 0 0 0 0) at hp
  rw [ProductNode1126Value] at hp
  rw [ProductNode1126Value]
  exact product_power (word 1798901932 1298761806 981246890 1525102094 0 0 0 0) (word 1798901932 1298761806 981246890 1525102094 0 0 0 0) (word 1999656549 1798138634 1272828366 1241825368 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1798901932 1298761806 981246890 1525102094 0 0 0 0 1798901932 1298761806 981246890 1525102094 0 0 0 0 1999656549 1798138634 1272828366 1241825368 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1129Value
def ProductNode1130 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1129
theorem ProductNode1130Value : ProductNode1130 = (word 1851829451 1448793621 398173085 336167089 0 0 0 0) := by
  unfold ProductNode1130
  rw [ProductNode1129Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1999656549 1798138634 1272828366 1241825368 0 0 0 0 1851829451 1448793621 398173085 336167089 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1130Value
def ProductNode1131 : WideExact := ProductNode1130 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1131Value : ProductNode1131 = (word 1851829450 1448793621 398173085 336167089 0 0 0 0) := by
  unfold ProductNode1131
  rw [ProductNode1130Value]
  exact product_sub (word 1851829451 1448793621 398173085 336167089 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1851829450 1448793621 398173085 336167089 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1851829450 1448793621 398173085 336167089 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1851829451 1448793621 398173085 336167089 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1131Value
def ProductNode1132 : WideExact := ProductNode1131 ^ 0
theorem ProductNode1132Value : ProductNode1132 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1132
  rw [ProductNode1131Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1132Value
def ProductNode1133 : WideExact := ProductNode1131 ^ 1
theorem ProductNode1133Value : ProductNode1133 = (word 1851829450 1448793621 398173085 336167089 0 0 0 0) := by
  unfold ProductNode1133
  have hp := ProductNode1132Value
  change (ProductNode1131) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1131Value] at hp
  rw [ProductNode1131Value]
  exact product_power (word 1851829450 1448793621 398173085 336167089 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1851829450 1448793621 398173085 336167089 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1851829450 1448793621 398173085 336167089 0 0 0 0 1851829450 1448793621 398173085 336167089 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1133Value
def ProductNode1134 : WideExact := ProductNode1131 ^ 2
theorem ProductNode1134Value : ProductNode1134 = (word 1372742883 1155452934 846415911 1744351164 0 0 0 0) := by
  unfold ProductNode1134
  have hp := ProductNode1133Value
  change (ProductNode1131) ^ 1 = (word 1851829450 1448793621 398173085 336167089 0 0 0 0) at hp
  rw [ProductNode1131Value] at hp
  rw [ProductNode1131Value]
  exact product_power (word 1851829450 1448793621 398173085 336167089 0 0 0 0) (word 1851829450 1448793621 398173085 336167089 0 0 0 0) (word 1372742883 1155452934 846415911 1744351164 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1851829450 1448793621 398173085 336167089 0 0 0 0 1851829450 1448793621 398173085 336167089 0 0 0 0 1372742883 1155452934 846415911 1744351164 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1134Value
def ProductNode1135 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1134
theorem ProductNode1135Value : ProductNode1135 = (word 598002119 163422221 1692831822 1341218681 0 0 0 0) := by
  unfold ProductNode1135
  rw [ProductNode1134Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1372742883 1155452934 846415911 1744351164 0 0 0 0 598002119 163422221 1692831822 1341218681 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1135Value
def ProductNode1136 : WideExact := ProductNode1135 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1136Value : ProductNode1136 = (word 598002118 163422221 1692831822 1341218681 0 0 0 0) := by
  unfold ProductNode1136
  rw [ProductNode1135Value]
  exact product_sub (word 598002119 163422221 1692831822 1341218681 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 598002118 163422221 1692831822 1341218681 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 598002118 163422221 1692831822 1341218681 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 598002119 163422221 1692831822 1341218681 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1136Value
def ProductNode1137 : WideExact := ProductNode1136 ^ 0
theorem ProductNode1137Value : ProductNode1137 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1137
  rw [ProductNode1136Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1137Value
def ProductNode1138 : WideExact := ProductNode1136 ^ 1
theorem ProductNode1138Value : ProductNode1138 = (word 598002118 163422221 1692831822 1341218681 0 0 0 0) := by
  unfold ProductNode1138
  have hp := ProductNode1137Value
  change (ProductNode1136) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1136Value] at hp
  rw [ProductNode1136Value]
  exact product_power (word 598002118 163422221 1692831822 1341218681 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 598002118 163422221 1692831822 1341218681 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 598002118 163422221 1692831822 1341218681 0 0 0 0 598002118 163422221 1692831822 1341218681 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1138Value
def ProductNode1139 : WideExact := ProductNode1136 ^ 2
theorem ProductNode1139Value : ProductNode1139 = (word 168817061 1045603279 917755920 1496125790 0 0 0 0) := by
  unfold ProductNode1139
  have hp := ProductNode1138Value
  change (ProductNode1136) ^ 1 = (word 598002118 163422221 1692831822 1341218681 0 0 0 0) at hp
  rw [ProductNode1136Value] at hp
  rw [ProductNode1136Value]
  exact product_power (word 598002118 163422221 1692831822 1341218681 0 0 0 0) (word 598002118 163422221 1692831822 1341218681 0 0 0 0) (word 168817061 1045603279 917755920 1496125790 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 598002118 163422221 1692831822 1341218681 0 0 0 0 598002118 163422221 1692831822 1341218681 0 0 0 0 168817061 1045603279 917755920 1496125790 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1139Value
def ProductNode1140 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1139
theorem ProductNode1140Value : ProductNode1140 = (word 337634122 2091206558 1835511840 844767933 0 0 0 0) := by
  unfold ProductNode1140
  rw [ProductNode1139Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 168817061 1045603279 917755920 1496125790 0 0 0 0 337634122 2091206558 1835511840 844767933 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1140Value
def ProductNode1141 : WideExact := ProductNode1140 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1141Value : ProductNode1141 = (word 337634121 2091206558 1835511840 844767933 0 0 0 0) := by
  unfold ProductNode1141
  rw [ProductNode1140Value]
  exact product_sub (word 337634122 2091206558 1835511840 844767933 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 337634121 2091206558 1835511840 844767933 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 337634121 2091206558 1835511840 844767933 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 337634122 2091206558 1835511840 844767933 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1141Value
def ProductNode1142 : WideExact := ProductNode1141 ^ 0
theorem ProductNode1142Value : ProductNode1142 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1142
  rw [ProductNode1141Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1142Value
def ProductNode1143 : WideExact := ProductNode1141 ^ 1
theorem ProductNode1143Value : ProductNode1143 = (word 337634121 2091206558 1835511840 844767933 0 0 0 0) := by
  unfold ProductNode1143
  have hp := ProductNode1142Value
  change (ProductNode1141) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1141Value] at hp
  rw [ProductNode1141Value]
  exact product_power (word 337634121 2091206558 1835511840 844767933 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 337634121 2091206558 1835511840 844767933 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 337634121 2091206558 1835511840 844767933 0 0 0 0 337634121 2091206558 1835511840 844767933 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1143Value
def ProductNode1144 : WideExact := ProductNode1141 ^ 2
theorem ProductNode1144Value : ProductNode1144 = (word 2099370411 1588305691 694663351 10540446 0 0 0 0) := by
  unfold ProductNode1144
  have hp := ProductNode1143Value
  change (ProductNode1141) ^ 1 = (word 337634121 2091206558 1835511840 844767933 0 0 0 0) at hp
  rw [ProductNode1141Value] at hp
  rw [ProductNode1141Value]
  exact product_power (word 337634121 2091206558 1835511840 844767933 0 0 0 0) (word 337634121 2091206558 1835511840 844767933 0 0 0 0) (word 2099370411 1588305691 694663351 10540446 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 337634121 2091206558 1835511840 844767933 0 0 0 0 337634121 2091206558 1835511840 844767933 0 0 0 0 2099370411 1588305691 694663351 10540446 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1144Value
def ProductNode1145 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1144
theorem ProductNode1145Value : ProductNode1145 = (word 2051257175 1029127735 1389326702 21080892 0 0 0 0) := by
  unfold ProductNode1145
  rw [ProductNode1144Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 2099370411 1588305691 694663351 10540446 0 0 0 0 2051257175 1029127735 1389326702 21080892 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1145Value
def ProductNode1146 : WideExact := ProductNode1145 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1146Value : ProductNode1146 = (word 2051257174 1029127735 1389326702 21080892 0 0 0 0) := by
  unfold ProductNode1146
  rw [ProductNode1145Value]
  exact product_sub (word 2051257175 1029127735 1389326702 21080892 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 2051257174 1029127735 1389326702 21080892 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 2051257174 1029127735 1389326702 21080892 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2051257175 1029127735 1389326702 21080892 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1146Value
def ProductNode1147 : WideExact := ProductNode1109 * ProductNode1111
theorem ProductNode1147Value : ProductNode1147 = (word 1716349695 1917257115 1505810212 1725514510 0 0 0 0) := by
  unfold ProductNode1147
  rw [ProductNode1109Value,ProductNode1111Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1161588242 262505265 511452668 1124597083 0 0 0 0 739848675 1789025050 731805655 1710543331 0 0 0 0 1716349695 1917257115 1505810212 1725514510 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1147Value
def ProductNode1148 : WideExact := (word 1 0 0 0 0 0 0 0) * ProductNode0757
theorem ProductNode1148Value : ProductNode1148 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1148
  rw [ProductNode0757Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode1148Value
def ProductNode1149 : WideExact := ProductNode1111 * ProductNode0761
theorem ProductNode1149Value : ProductNode1149 = (word 287309840 892078407 1089818859 1076099623 913218129 341964462 1858349132 2003866000) := by
  unfold ProductNode1149
  rw [ProductNode1111Value,ProductNode0761Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 739848675 1789025050 731805655 1710543331 0 0 0 0 1334999239 990956020 1916508451 1378833822 678269772 363014294 1614212385 1347683965 287309840 892078407 1089818859 1076099623 913218129 341964462 1858349132 2003866000
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1149Value
def ProductNode1150 : WideExact := ProductNode1109 * ProductNode0760
theorem ProductNode1150Value : ProductNode1150 = (word 269960321 356040024 1177697052 68273807 603295850 1849676611 343862930 1841129473) := by
  unfold ProductNode1150
  rw [ProductNode1109Value,ProductNode0760Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1161588242 262505265 511452668 1124597083 0 0 0 0 1744674869 445774812 204632107 744441728 1542353363 357997795 565234927 253761519 269960321 356040024 1177697052 68273807 603295850 1849676611 343862930 1841129473
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1150Value
def ProductNode1151 : WideExact := ProductNode1147 * ProductNode0759
theorem ProductNode1151Value : ProductNode1151 = (word 1017679527 1032504489 1103514400 776496563 938332346 95788896 1419699493 323835399) := by
  unfold ProductNode1151
  rw [ProductNode1147Value,ProductNode0759Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1716349695 1917257115 1505810212 1725514510 0 0 0 0 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953 1017679527 1032504489 1103514400 776496563 938332346 95788896 1419699493 323835399
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1151Value
def ProductNode1152 : WideExact := ProductNode1151 + (word 0 0 0 0 0 0 0 0)
theorem ProductNode1152Value : ProductNode1152 = (word 1017679527 1032504489 1103514400 776496563 938332346 95788896 1419699493 323835399) := by
  unfold ProductNode1152
  rw [ProductNode1151Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode1152Value
def ProductNode1153 : WideExact := ProductNode1150 + ProductNode1152
theorem ProductNode1153Value : ProductNode1153 = (word 1287639848 1388544513 133727805 844770370 1541628196 1945465507 1763562423 17481225) := by
  unfold ProductNode1153
  rw [ProductNode1150Value,ProductNode1152Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 269960321 356040024 1177697052 68273807 603295850 1849676611 343862930 1841129473 1 0 0 0 0 0 0 0 1017679527 1032504489 1103514400 776496563 938332346 95788896 1419699493 323835399 1287639848 1388544513 133727805 844770370 1541628196 1945465507 1763562423 17481225
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1153Value
def ProductNode1154 : WideExact := ProductNode1149 + ProductNode1153
theorem ProductNode1154Value : ProductNode1154 = (word 1574949688 133139273 1223546664 1920869993 307362678 139946322 1474427908 2021347225) := by
  unfold ProductNode1154
  rw [ProductNode1149Value,ProductNode1153Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 287309840 892078407 1089818859 1076099623 913218129 341964462 1858349132 2003866000 1 0 0 0 0 0 0 0 1287639848 1388544513 133727805 844770370 1541628196 1945465507 1763562423 17481225 1574949688 133139273 1223546664 1920869993 307362678 139946322 1474427908 2021347225
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1154Value
def ProductNode1155 : WideExact := ProductNode1148 + ProductNode1154
theorem ProductNode1155Value : ProductNode1155 = (word 1574949689 133139273 1223546664 1920869993 307362678 139946322 1474427908 2021347225) := by
  unfold ProductNode1155
  rw [ProductNode1148Value,ProductNode1154Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1574949688 133139273 1223546664 1920869993 307362678 139946322 1474427908 2021347225 1574949689 133139273 1223546664 1920869993 307362678 139946322 1474427908 2021347225
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1155Value
def ProductNode1156 : WideExact := (AspisR1.RoundPairing.quarter) * ProductNode1155
theorem ProductNode1156Value : ProductNode1156 = (word 930608334 570155730 305886666 1017088410 1150582493 1108728404 368606977 1042207718) := by
  unfold ProductNode1156
  rw [QuarterValue,ProductNode1155Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 536870912 0 0 0 0 0 0 0 1574949689 133139273 1223546664 1920869993 307362678 139946322 1474427908 2021347225 930608334 570155730 305886666 1017088410 1150582493 1108728404 368606977 1042207718
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1156Value
def ProductNode1157 : WideExact := ProductNode1116 * ProductNode1121
theorem ProductNode1157Value : ProductNode1157 = (word 255964761 278693606 1794191952 1834220911 0 0 0 0) := by
  unfold ProductNode1157
  rw [ProductNode1116Value,ProductNode1121Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1686541076 477054450 844259834 1232092494 0 0 0 0 1558830837 1371267055 1833201187 1968765516 0 0 0 0 255964761 278693606 1794191952 1834220911 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1157Value
def ProductNode1158 : WideExact := (word 1 0 0 0 0 0 0 0) * ProductNode0756
theorem ProductNode1158Value : ProductNode1158 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1158
  rw [ProductNode0756Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode1158Value
def ProductNode1159 : WideExact := ProductNode1116 * ProductNode0772
theorem ProductNode1159Value : ProductNode1159 = (word 610447964 363386304 984195514 353636689 1978403162 865828080 1947076565 1524521266) := by
  unfold ProductNode1159
  rw [ProductNode1116Value,ProductNode0772Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1686541076 477054450 844259834 1232092494 0 0 0 0 2103074765 657664764 381191683 1347250857 1958677363 554968847 1616593492 33084383 610447964 363386304 984195514 353636689 1978403162 865828080 1947076565 1524521266
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1159Value
def ProductNode1160 : WideExact := ProductNode1121 * ProductNode0771
theorem ProductNode1160Value : ProductNode1160 = (word 1787040295 985281806 954930856 1812542781 2087384310 143374108 750732109 429704114) := by
  unfold ProductNode1160
  rw [ProductNode1121Value,ProductNode0771Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1558830837 1371267055 1833201187 1968765516 0 0 0 0 1355025309 1052374735 1869845368 294929944 454033891 71678263 353522050 972338466 1787040295 985281806 954930856 1812542781 2087384310 143374108 750732109 429704114
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1160Value
def ProductNode1161 : WideExact := ProductNode1157 * ProductNode0770
theorem ProductNode1161Value : ProductNode1161 = (word 526677884 150432239 267030620 1892052377 1438955123 53758069 1801537218 499193950) := by
  unfold ProductNode1161
  rw [ProductNode1157Value,ProductNode0770Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 255964761 278693606 1794191952 1834220911 0 0 0 0 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045 526677884 150432239 267030620 1892052377 1438955123 53758069 1801537218 499193950
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1161Value
def ProductNode1162 : WideExact := ProductNode1161 + (word 0 0 0 0 0 0 0 0)
theorem ProductNode1162Value : ProductNode1162 = (word 526677884 150432239 267030620 1892052377 1438955123 53758069 1801537218 499193950) := by
  unfold ProductNode1162
  rw [ProductNode1161Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode1162Value
def ProductNode1163 : WideExact := ProductNode1160 + ProductNode1162
theorem ProductNode1163Value : ProductNode1163 = (word 166234532 1135714045 1221961476 1557111511 1378855786 197132177 404785680 928898064) := by
  unfold ProductNode1163
  rw [ProductNode1160Value,ProductNode1162Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1787040295 985281806 954930856 1812542781 2087384310 143374108 750732109 429704114 1 0 0 0 0 0 0 0 526677884 150432239 267030620 1892052377 1438955123 53758069 1801537218 499193950 166234532 1135714045 1221961476 1557111511 1378855786 197132177 404785680 928898064
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1163Value
def ProductNode1164 : WideExact := ProductNode1159 + ProductNode1163
theorem ProductNode1164Value : ProductNode1164 = (word 776682496 1499100349 58673343 1910748200 1209775301 1062960257 204378598 305935683) := by
  unfold ProductNode1164
  rw [ProductNode1159Value,ProductNode1163Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 610447964 363386304 984195514 353636689 1978403162 865828080 1947076565 1524521266 1 0 0 0 0 0 0 0 166234532 1135714045 1221961476 1557111511 1378855786 197132177 404785680 928898064 776682496 1499100349 58673343 1910748200 1209775301 1062960257 204378598 305935683
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1164Value
def ProductNode1165 : WideExact := ProductNode1158 + ProductNode1164
theorem ProductNode1165Value : ProductNode1165 = (word 776682497 1499100349 58673343 1910748200 1209775301 1062960257 204378598 305935683) := by
  unfold ProductNode1165
  rw [ProductNode1158Value,ProductNode1164Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 776682496 1499100349 58673343 1910748200 1209775301 1062960257 204378598 305935683 776682497 1499100349 58673343 1910748200 1209775301 1062960257 204378598 305935683
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1165Value
def ProductNode1166 : WideExact := (AspisR1.RoundPairing.quarter) * ProductNode1165
theorem ProductNode1166Value : ProductNode1166 = (word 731041536 911645999 1625281071 477687050 839314737 802610976 1124836473 1687096656) := by
  unfold ProductNode1166
  rw [QuarterValue,ProductNode1165Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 536870912 0 0 0 0 0 0 0 776682497 1499100349 58673343 1910748200 1209775301 1062960257 204378598 305935683 731041536 911645999 1625281071 477687050 839314737 802610976 1124836473 1687096656
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1166Value
def ProductNode1167 : WideExact := ProductNode1156 * ProductNode1166
theorem ProductNode1167Value : ProductNode1167 = (word 1887870060 341922219 1538308072 1127953047 262160949 970064850 1048125323 2095772752) := by
  unfold ProductNode1167
  rw [ProductNode1156Value,ProductNode1166Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 930608334 570155730 305886666 1017088410 1150582493 1108728404 368606977 1042207718 731041536 911645999 1625281071 477687050 839314737 802610976 1124836473 1687096656 1887870060 341922219 1538308072 1127953047 262160949 970064850 1048125323 2095772752
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1167Value
def ProductNode1168 : WideExact := ProductNode1126 * ProductNode1131
theorem ProductNode1168Value : ProductNode1168 = (word 631286644 423027394 1748982162 52317385 0 0 0 0) := by
  unfold ProductNode1168
  rw [ProductNode1126Value,ProductNode1131Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1798901932 1298761806 981246890 1525102094 0 0 0 0 1851829450 1448793621 398173085 336167089 0 0 0 0 631286644 423027394 1748982162 52317385 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1168Value
def ProductNode1169 : WideExact := ProductNode0887 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode1169Value : ProductNode1169 = (word 1130136217 1408506513 373945108 693745312 0 0 0 0) := by
  unfold ProductNode1169
  rw [ProductNode0887Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode1169Value
def ProductNode1170 : WideExact := ProductNode0888 * ProductNode1126
theorem ProductNode1170Value : ProductNode1170 = (word 1351982795 1473734767 1208596112 1268549422 0 0 0 0) := by
  unfold ProductNode1170
  rw [ProductNode0888Value,ProductNode1126Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2128509317 1171790296 1215385065 890044841 0 0 0 0 1798901932 1298761806 981246890 1525102094 0 0 0 0 1351982795 1473734767 1208596112 1268549422 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1170Value
def ProductNode1171 : WideExact := ProductNode0890 * ProductNode1131
theorem ProductNode1171Value : ProductNode1171 = (word 585089968 194754150 989670787 1249525121 0 0 0 0) := by
  unfold ProductNode1171
  rw [ProductNode0890Value,ProductNode1131Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1302136825 889292559 674103110 655592679 0 0 0 0 1851829450 1448793621 398173085 336167089 0 0 0 0 585089968 194754150 989670787 1249525121 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1171Value
def ProductNode1172 : WideExact := ProductNode0891 * ProductNode1168
theorem ProductNode1172Value : ProductNode1172 = (word 1748471576 1335936434 1893521200 1349854741 0 0 0 0) := by
  unfold ProductNode1172
  rw [ProductNode0891Value,ProductNode1168Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1881668583 825377926 2031534011 2055584462 0 0 0 0 631286644 423027394 1748982162 52317385 0 0 0 0 1748471576 1335936434 1893521200 1349854741 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1172Value
def ProductNode1173 : WideExact := ProductNode1172 + (word 0 0 0 0 0 0 0 0)
theorem ProductNode1173Value : ProductNode1173 = (word 1748471576 1335936434 1893521200 1349854741 0 0 0 0) := by
  unfold ProductNode1173
  rw [ProductNode1172Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode1173Value
def ProductNode1174 : WideExact := ProductNode1171 + ProductNode1173
theorem ProductNode1174Value : ProductNode1174 = (word 186077897 1530690584 735708340 451896215 0 0 0 0) := by
  unfold ProductNode1174
  rw [ProductNode1171Value,ProductNode1173Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 585089968 194754150 989670787 1249525121 0 0 0 0 1 0 0 0 0 0 0 0 1748471576 1335936434 1893521200 1349854741 0 0 0 0 186077897 1530690584 735708340 451896215 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1174Value
def ProductNode1175 : WideExact := ProductNode1170 + ProductNode1174
theorem ProductNode1175Value : ProductNode1175 = (word 1538060692 856941704 1944304452 1720445637 0 0 0 0) := by
  unfold ProductNode1175
  rw [ProductNode1170Value,ProductNode1174Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1351982795 1473734767 1208596112 1268549422 0 0 0 0 1 0 0 0 0 0 0 0 186077897 1530690584 735708340 451896215 0 0 0 0 1538060692 856941704 1944304452 1720445637 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1175Value
def ProductNode1176 : WideExact := ProductNode1169 + ProductNode1175
theorem ProductNode1176Value : ProductNode1176 = (word 520713262 117964570 170765913 266707302 0 0 0 0) := by
  unfold ProductNode1176
  rw [ProductNode1169Value,ProductNode1175Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1130136217 1408506513 373945108 693745312 0 0 0 0 1 0 0 0 0 0 0 0 1538060692 856941704 1944304452 1720445637 0 0 0 0 520713262 117964570 170765913 266707302 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1176Value
def ProductNode1177 : WideExact := ProductNode1167 * ProductNode1176
theorem ProductNode1177Value : ProductNode1177 = (word 1067678221 1567556469 1420438373 1447910776 2091812799 1054877521 838575874 284235932) := by
  unfold ProductNode1177
  rw [ProductNode1167Value,ProductNode1176Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1887870060 341922219 1538308072 1127953047 262160949 970064850 1048125323 2095772752 520713262 117964570 170765913 266707302 0 0 0 0 1067678221 1567556469 1420438373 1447910776 2091812799 1054877521 838575874 284235932
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1177Value
def ProductNode1178 : WideExact := ProductNode1136 * ProductNode1141
theorem ProductNode1178Value : ProductNode1178 = (word 1769199116 847630122 1166322145 837912802 0 0 0 0) := by
  unfold ProductNode1178
  rw [ProductNode1136Value,ProductNode1141Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 598002118 163422221 1692831822 1341218681 0 0 0 0 337634121 2091206558 1835511840 844767933 0 0 0 0 1769199116 847630122 1166322145 837912802 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1178Value
def ProductNode1179 : WideExact := ProductNode0902 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode1179Value : ProductNode1179 = (word 323836452 270823219 1310412563 2040462057 0 0 0 0) := by
  unfold ProductNode1179
  rw [ProductNode0902Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode1179Value
def ProductNode1180 : WideExact := ProductNode0903 * ProductNode1136
theorem ProductNode1180Value : ProductNode1180 = (word 578724314 946027160 1504356408 284547974 0 0 0 0) := by
  unfold ProductNode1180
  rw [ProductNode0903Value,ProductNode1136Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1060676639 1688242967 1779444320 777283277 0 0 0 0 598002118 163422221 1692831822 1341218681 0 0 0 0 578724314 946027160 1504356408 284547974 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1180Value
def ProductNode1181 : WideExact := ProductNode0905 * ProductNode1141
theorem ProductNode1181Value : ProductNode1181 = (word 254691755 512229797 808496171 387148657 0 0 0 0) := by
  unfold ProductNode1181
  rw [ProductNode0905Value,ProductNode1141Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 945913637 115163316 1368141160 2074888470 0 0 0 0 337634121 2091206558 1835511840 844767933 0 0 0 0 254691755 512229797 808496171 387148657 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1181Value
def ProductNode1182 : WideExact := ProductNode0906 * ProductNode1178
theorem ProductNode1182Value : ProductNode1182 = (word 376140958 1486190853 1797432541 307844212 0 0 0 0) := by
  unfold ProductNode1182
  rw [ProductNode0906Value,ProductNode1178Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1964540567 73254145 1984452898 1549817137 0 0 0 0 1769199116 847630122 1166322145 837912802 0 0 0 0 376140958 1486190853 1797432541 307844212 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1182Value
def ProductNode1183 : WideExact := ProductNode1182 + (word 0 0 0 0 0 0 0 0)
theorem ProductNode1183Value : ProductNode1183 = (word 376140958 1486190853 1797432541 307844212 0 0 0 0) := by
  unfold ProductNode1183
  rw [ProductNode1182Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode1183Value
def ProductNode1184 : WideExact := ProductNode1181 + ProductNode1183
theorem ProductNode1184Value : ProductNode1184 = (word 630832713 1998420650 458445065 694992869 0 0 0 0) := by
  unfold ProductNode1184
  rw [ProductNode1181Value,ProductNode1183Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 254691755 512229797 808496171 387148657 0 0 0 0 1 0 0 0 0 0 0 0 376140958 1486190853 1797432541 307844212 0 0 0 0 630832713 1998420650 458445065 694992869 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1184Value
def ProductNode1185 : WideExact := ProductNode1180 + ProductNode1184
theorem ProductNode1185Value : ProductNode1185 = (word 1209557027 796964163 1962801473 979540843 0 0 0 0) := by
  unfold ProductNode1185
  rw [ProductNode1180Value,ProductNode1184Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 578724314 946027160 1504356408 284547974 0 0 0 0 1 0 0 0 0 0 0 0 630832713 1998420650 458445065 694992869 0 0 0 0 1209557027 796964163 1962801473 979540843 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1185Value
def ProductNode1186 : WideExact := ProductNode1179 + ProductNode1185
theorem ProductNode1186Value : ProductNode1186 = (word 1533393479 1067787382 1125730389 872519253 0 0 0 0) := by
  unfold ProductNode1186
  rw [ProductNode1179Value,ProductNode1185Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 323836452 270823219 1310412563 2040462057 0 0 0 0 1 0 0 0 0 0 0 0 1209557027 796964163 1962801473 979540843 0 0 0 0 1533393479 1067787382 1125730389 872519253 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1186Value
def ProductNode1187 : WideExact := ProductNode1177 * ProductNode1186
theorem ProductNode1187Value : ProductNode1187 = (word 592792359 335397149 1457891829 1694620370 473125474 1758546710 31327365 54700688) := by
  unfold ProductNode1187
  rw [ProductNode1177Value,ProductNode1186Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1067678221 1567556469 1420438373 1447910776 2091812799 1054877521 838575874 284235932 1533393479 1067787382 1125730389 872519253 0 0 0 0 592792359 335397149 1457891829 1694620370 473125474 1758546710 31327365 54700688
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1187Value
def ProductNode1188 : WideExact := ProductNode1146 ^ 0
theorem ProductNode1188Value : ProductNode1188 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1188
  rw [ProductNode1146Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1188Value
def ProductNode1189 : WideExact := ProductNode1146 ^ 1
theorem ProductNode1189Value : ProductNode1189 = (word 2051257174 1029127735 1389326702 21080892 0 0 0 0) := by
  unfold ProductNode1189
  have hp := ProductNode1188Value
  change (ProductNode1146) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1146Value] at hp
  rw [ProductNode1146Value]
  exact product_power (word 2051257174 1029127735 1389326702 21080892 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 2051257174 1029127735 1389326702 21080892 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2051257174 1029127735 1389326702 21080892 0 0 0 0 2051257174 1029127735 1389326702 21080892 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1189Value
def ProductNode1190 : WideExact := ProductNode1146 ^ 2
theorem ProductNode1190Value : ProductNode1190 = (word 347092768 1859230283 1017258462 1704597214 0 0 0 0) := by
  unfold ProductNode1190
  have hp := ProductNode1189Value
  change (ProductNode1146) ^ 1 = (word 2051257174 1029127735 1389326702 21080892 0 0 0 0) at hp
  rw [ProductNode1146Value] at hp
  rw [ProductNode1146Value]
  exact product_power (word 2051257174 1029127735 1389326702 21080892 0 0 0 0) (word 2051257174 1029127735 1389326702 21080892 0 0 0 0) (word 347092768 1859230283 1017258462 1704597214 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2051257174 1029127735 1389326702 21080892 0 0 0 0 2051257174 1029127735 1389326702 21080892 0 0 0 0 347092768 1859230283 1017258462 1704597214 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1190Value
def ProductNode1191 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1190
theorem ProductNode1191Value : ProductNode1191 = (word 694185536 1570976919 2034516924 1261710781 0 0 0 0) := by
  unfold ProductNode1191
  rw [ProductNode1190Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 347092768 1859230283 1017258462 1704597214 0 0 0 0 694185536 1570976919 2034516924 1261710781 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1191Value
def ProductNode1192 : WideExact := ProductNode1191 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1192Value : ProductNode1192 = (word 694185535 1570976919 2034516924 1261710781 0 0 0 0) := by
  unfold ProductNode1192
  rw [ProductNode1191Value]
  exact product_sub (word 694185536 1570976919 2034516924 1261710781 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 694185535 1570976919 2034516924 1261710781 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 694185535 1570976919 2034516924 1261710781 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 694185536 1570976919 2034516924 1261710781 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1192Value
def ProductNode1193 : WideExact := ProductNode1146 * ProductNode1192
theorem ProductNode1193Value : ProductNode1193 = (word 295804487 770441095 401683020 1938538806 0 0 0 0) := by
  unfold ProductNode1193
  rw [ProductNode1146Value,ProductNode1192Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2051257174 1029127735 1389326702 21080892 0 0 0 0 694185535 1570976919 2034516924 1261710781 0 0 0 0 295804487 770441095 401683020 1938538806 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1193Value
def ProductNode1194 : WideExact := ProductNode0007 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode1194Value : ProductNode1194 = (word 115680383 1429707412 93402289 1558065559 0 0 0 0) := by
  unfold ProductNode1194
  rw [ProductNode0007Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode1194Value
def ProductNode1195 : WideExact := ProductNode0038 * ProductNode1146
theorem ProductNode1195Value : ProductNode1195 = (word 314477138 393513610 956976021 1135896870 0 0 0 0) := by
  unfold ProductNode1195
  rw [ProductNode0038Value,ProductNode1146Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1391948925 1359646253 1332623366 2021251234 0 0 0 0 2051257174 1029127735 1389326702 21080892 0 0 0 0 314477138 393513610 956976021 1135896870 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1195Value
def ProductNode1196 : WideExact := ProductNode0070 * ProductNode1192
theorem ProductNode1196Value : ProductNode1196 = (word 825786019 512693990 261143208 667417559 0 0 0 0) := by
  unfold ProductNode1196
  rw [ProductNode0070Value,ProductNode1192Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 488134743 282955627 892637400 1526782280 0 0 0 0 694185535 1570976919 2034516924 1261710781 0 0 0 0 825786019 512693990 261143208 667417559 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1196Value
def ProductNode1197 : WideExact := ProductNode0101 * ProductNode1193
theorem ProductNode1197Value : ProductNode1197 = (word 342060448 2136026809 816283683 410664822 0 0 0 0) := by
  unfold ProductNode1197
  rw [ProductNode0101Value,ProductNode1193Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 151719597 1222658002 1976304239 1336351868 0 0 0 0 295804487 770441095 401683020 1938538806 0 0 0 0 342060448 2136026809 816283683 410664822 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1197Value
def ProductNode1198 : WideExact := ProductNode1197 + (word 0 0 0 0 0 0 0 0)
theorem ProductNode1198Value : ProductNode1198 = (word 342060448 2136026809 816283683 410664822 0 0 0 0) := by
  unfold ProductNode1198
  rw [ProductNode1197Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode1198Value
def ProductNode1199 : WideExact := ProductNode1196 + ProductNode1198
theorem ProductNode1199Value : ProductNode1199 = (word 1167846467 501237152 1077426891 1078082381 0 0 0 0) := by
  unfold ProductNode1199
  rw [ProductNode1196Value,ProductNode1198Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 825786019 512693990 261143208 667417559 0 0 0 0 1 0 0 0 0 0 0 0 342060448 2136026809 816283683 410664822 0 0 0 0 1167846467 501237152 1077426891 1078082381 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1199Value
end AspisRefine.PinnedArithmetic
