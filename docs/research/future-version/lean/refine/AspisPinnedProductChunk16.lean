import AspisPinnedProductChunk15
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1
attribute [local irreducible] word
def ProductNode1200 : WideExact := ProductNode1158 ^ 0
theorem ProductNode1200Value : ProductNode1200 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1200
  rw [ProductNode1158Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1200Value
def ProductNode1201 : WideExact := ProductNode1158 ^ 1
theorem ProductNode1201Value : ProductNode1201 = (word 2051257174 1029127735 1389326702 21080892 0 0 0 0) := by
  unfold ProductNode1201
  have hp := ProductNode1200Value
  change (ProductNode1158) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1158Value] at hp
  rw [ProductNode1158Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2051257174 1029127735 1389326702 21080892 0 0 0 0 2051257174 1029127735 1389326702 21080892 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1201Value
def ProductNode1202 : WideExact := ProductNode1158 ^ 2
theorem ProductNode1202Value : ProductNode1202 = (word 347092768 1859230283 1017258462 1704597214 0 0 0 0) := by
  unfold ProductNode1202
  have hp := ProductNode1201Value
  change (ProductNode1158) ^ 1 = (word 2051257174 1029127735 1389326702 21080892 0 0 0 0) at hp
  rw [ProductNode1158Value] at hp
  rw [ProductNode1158Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 2051257174 1029127735 1389326702 21080892 0 0 0 0 2051257174 1029127735 1389326702 21080892 0 0 0 0 347092768 1859230283 1017258462 1704597214 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1202Value
def ProductNode1203 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1202
theorem ProductNode1203Value : ProductNode1203 = (word 694185536 1570976919 2034516924 1261710781 0 0 0 0) := by
  unfold ProductNode1203
  rw [ProductNode1202Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 347092768 1859230283 1017258462 1704597214 0 0 0 0 694185536 1570976919 2034516924 1261710781 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1203Value
def ProductNode1204 : WideExact := ProductNode1203 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1204Value : ProductNode1204 = (word 694185535 1570976919 2034516924 1261710781 0 0 0 0) := by
  unfold ProductNode1204
  rw [ProductNode1203Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 694185535 1570976919 2034516924 1261710781 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 694185536 1570976919 2034516924 1261710781 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1204Value
def ProductNode1205 : WideExact := ProductNode1158 * ProductNode1204
theorem ProductNode1205Value : ProductNode1205 = (word 295804487 770441095 401683020 1938538806 0 0 0 0) := by
  unfold ProductNode1205
  rw [ProductNode1158Value,ProductNode1204Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2051257174 1029127735 1389326702 21080892 0 0 0 0 694185535 1570976919 2034516924 1261710781 0 0 0 0 295804487 770441095 401683020 1938538806 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1205Value
def ProductNode1206 : WideExact := ProductNode0921 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode1206Value : ProductNode1206 = (word 115680383 1429707412 93402289 1558065559 0 0 0 0) := by
  unfold ProductNode1206
  rw [ProductNode0921Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode1206Value
def ProductNode1207 : WideExact := ProductNode0923 * ProductNode1158
theorem ProductNode1207Value : ProductNode1207 = (word 314477138 393513610 956976021 1135896870 0 0 0 0) := by
  unfold ProductNode1207
  rw [ProductNode0923Value,ProductNode1158Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1391948925 1359646253 1332623366 2021251234 0 0 0 0 2051257174 1029127735 1389326702 21080892 0 0 0 0 314477138 393513610 956976021 1135896870 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1207Value
def ProductNode1208 : WideExact := ProductNode0925 * ProductNode1204
theorem ProductNode1208Value : ProductNode1208 = (word 825786019 512693990 261143208 667417559 0 0 0 0) := by
  unfold ProductNode1208
  rw [ProductNode0925Value,ProductNode1204Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 488134743 282955627 892637400 1526782280 0 0 0 0 694185535 1570976919 2034516924 1261710781 0 0 0 0 825786019 512693990 261143208 667417559 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1208Value
def ProductNode1209 : WideExact := ProductNode0927 * ProductNode1205
theorem ProductNode1209Value : ProductNode1209 = (word 342060448 2136026809 816283683 410664822 0 0 0 0) := by
  unfold ProductNode1209
  rw [ProductNode0927Value,ProductNode1205Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 151719597 1222658002 1976304239 1336351868 0 0 0 0 295804487 770441095 401683020 1938538806 0 0 0 0 342060448 2136026809 816283683 410664822 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1209Value
def ProductNode1210 : WideExact := ProductNode1209 + (word 0 0 0 0 0 0 0 0)
theorem ProductNode1210Value : ProductNode1210 = (word 342060448 2136026809 816283683 410664822 0 0 0 0) := by
  unfold ProductNode1210
  rw [ProductNode1209Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode1210Value
def ProductNode1211 : WideExact := ProductNode1208 + ProductNode1210
theorem ProductNode1211Value : ProductNode1211 = (word 1167846467 501237152 1077426891 1078082381 0 0 0 0) := by
  unfold ProductNode1211
  rw [ProductNode1208Value,ProductNode1210Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 825786019 512693990 261143208 667417559 0 0 0 0 1 0 0 0 0 0 0 0 342060448 2136026809 816283683 410664822 0 0 0 0 1167846467 501237152 1077426891 1078082381 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1211Value
def ProductNode1212 : WideExact := ProductNode1207 + ProductNode1211
theorem ProductNode1212Value : ProductNode1212 = (word 1482323605 894750762 2034402912 66495604 0 0 0 0) := by
  unfold ProductNode1212
  rw [ProductNode1207Value,ProductNode1211Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 314477138 393513610 956976021 1135896870 0 0 0 0 1 0 0 0 0 0 0 0 1167846467 501237152 1077426891 1078082381 0 0 0 0 1482323605 894750762 2034402912 66495604 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1212Value
def ProductNode1213 : WideExact := ProductNode1206 + ProductNode1212
theorem ProductNode1213Value : ProductNode1213 = (word 1598003988 176974527 2127805201 1624561163 0 0 0 0) := by
  unfold ProductNode1213
  rw [ProductNode1206Value,ProductNode1212Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 115680383 1429707412 93402289 1558065559 0 0 0 0 1 0 0 0 0 0 0 0 1482323605 894750762 2034402912 66495604 0 0 0 0 1598003988 176974527 2127805201 1624561163 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1213Value
def ProductNode1214 : WideExact := ProductNode1199 * ProductNode1213
theorem ProductNode1214Value : ProductNode1214 = (word 1070292489 1179038181 1692590227 209436612 1023135893 1132698572 47793439 705413453) := by
  unfold ProductNode1214
  rw [ProductNode1199Value,ProductNode1213Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 592792359 335397149 1457891829 1694620370 473125474 1758546710 31327365 54700688 1598003988 176974527 2127805201 1624561163 0 0 0 0 1070292489 1179038181 1692590227 209436612 1023135893 1132698572 47793439 705413453
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1214Value
def ProductNode1215 : WideExact := (ProductParameter1) ^ 0
theorem ProductNode1215Value : ProductNode1215 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1215
  rw [show (ProductParameter1) = (word 180753140 806197302 1896576299 1330477368 0 0 0 0) from rfl]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1215Value
def ProductNode1216 : WideExact := (ProductParameter1) ^ 1
theorem ProductNode1216Value : ProductNode1216 = (word 180753140 806197302 1896576299 1330477368 0 0 0 0) := by
  unfold ProductNode1216
  have hp := ProductNode1215Value
  change (ProductParameter1) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 180753140 806197302 1896576299 1330477368 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [show (ProductParameter1) = (word 180753140 806197302 1896576299 1330477368 0 0 0 0) from rfl]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 180753140 806197302 1896576299 1330477368 0 0 0 0 180753140 806197302 1896576299 1330477368 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1216Value
def ProductNode1217 : WideExact := (ProductParameter1) ^ 2
theorem ProductNode1217Value : ProductNode1217 = (word 1541644903 693052940 1207989841 669750799 0 0 0 0) := by
  unfold ProductNode1217
  have hp := ProductNode1216Value
  change (ProductParameter1) ^ 1 = (word 180753140 806197302 1896576299 1330477368 0 0 0 0) at hp
  change (word 180753140 806197302 1896576299 1330477368 0 0 0 0) ^ 1 = (word 180753140 806197302 1896576299 1330477368 0 0 0 0) at hp
  rw [show (ProductParameter1) = (word 180753140 806197302 1896576299 1330477368 0 0 0 0) from rfl]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 180753140 806197302 1896576299 1330477368 0 0 0 0 180753140 806197302 1896576299 1330477368 0 0 0 0 1541644903 693052940 1207989841 669750799 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1217Value
def ProductNode1218 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1217
theorem ProductNode1218Value : ProductNode1218 = (word 1541644904 693052940 1207989841 669750799 0 0 0 0) := by
  unfold ProductNode1218
  rw [ProductNode1217Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1541644903 693052940 1207989841 669750799 0 0 0 0 1541644904 693052940 1207989841 669750799 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1218Value
def ProductNode1219 : WideExact := ProductNode1218⁻¹
theorem ProductNode1219Value : ProductNode1219 = (word 1707956366 784658333 1782559856 1410080770 0 0 0 0) := by
  unfold ProductNode1219
  rw [ProductNode1218Value]
  exact product_inverse _ _ (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1541644904 693052940 1207989841 669750799 0 0 0 0 1707956366 784658333 1782559856 1410080770 0 0 0 0 1 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1219Value
def ProductNode1220 : WideExact := (word 1 0 0 0 0 0 0 0) - ProductNode1217
theorem ProductNode1220Value : ProductNode1220 = (word 605838745 1454430707 939493806 1477732848 0 0 0 0) := by
  unfold ProductNode1220
  rw [ProductNode1217Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 605838745 1454430707 939493806 1477732848 0 0 0 0 1 0 0 0 0 0 0 0 1541644903 693052940 1207989841 669750799 0 0 0 0 1 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1220Value
def ProductNode1221 : WideExact := ProductNode1220 * ProductNode1219
theorem ProductNode1221Value : ProductNode1221 = (word 1268429084 1569316666 1417636065 672677893 0 0 0 0) := by
  unfold ProductNode1221
  rw [ProductNode1220Value,ProductNode1219Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 605838745 1454430707 939493806 1477732848 0 0 0 0 1707956366 784658333 1782559856 1410080770 0 0 0 0 1268429084 1569316666 1417636065 672677893 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1221Value
def ProductNode1222 : WideExact := (word 2 0 0 0 0 0 0 0) * (ProductParameter1)
theorem ProductNode1222Value : ProductNode1222 = (word 361506280 1612394604 1645668951 513471089 0 0 0 0) := by
  unfold ProductNode1222
  rw [show (ProductParameter1) = (word 180753140 806197302 1896576299 1330477368 0 0 0 0) from rfl]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 180753140 806197302 1896576299 1330477368 0 0 0 0 361506280 1612394604 1645668951 513471089 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1222Value
def ProductNode1223 : WideExact := ProductNode1222 * ProductNode1219
theorem ProductNode1223Value : ProductNode1223 = (word 671314189 638456583 6622410 227315206 0 0 0 0) := by
  unfold ProductNode1223
  rw [ProductNode1222Value,ProductNode1219Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 361506280 1612394604 1645668951 513471089 0 0 0 0 1707956366 784658333 1782559856 1410080770 0 0 0 0 671314189 638456583 6622410 227315206 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1223Value
def ProductNode1224 : WideExact := ProductNode1221 ^ 0
theorem ProductNode1224Value : ProductNode1224 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1224
  rw [ProductNode1221Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1224Value
def ProductNode1225 : WideExact := ProductNode1221 ^ 1
theorem ProductNode1225Value : ProductNode1225 = (word 1268429084 1569316666 1417636065 672677893 0 0 0 0) := by
  unfold ProductNode1225
  have hp := ProductNode1224Value
  change (ProductNode1221) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1221Value] at hp
  rw [ProductNode1221Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1268429084 1569316666 1417636065 672677893 0 0 0 0 1268429084 1569316666 1417636065 672677893 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1225Value
def ProductNode1226 : WideExact := ProductNode1221 ^ 2
theorem ProductNode1226Value : ProductNode1226 = (word 909622259 1722732467 1190283644 1778052925 0 0 0 0) := by
  unfold ProductNode1226
  have hp := ProductNode1225Value
  change (ProductNode1221) ^ 1 = (word 1268429084 1569316666 1417636065 672677893 0 0 0 0) at hp
  rw [ProductNode1221Value] at hp
  rw [ProductNode1221Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1268429084 1569316666 1417636065 672677893 0 0 0 0 1268429084 1569316666 1417636065 672677893 0 0 0 0 909622259 1722732467 1190283644 1778052925 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1226Value
def ProductNode1227 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1226
theorem ProductNode1227Value : ProductNode1227 = (word 1819244518 1297981287 233083641 1408622203 0 0 0 0) := by
  unfold ProductNode1227
  rw [ProductNode1226Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 909622259 1722732467 1190283644 1778052925 0 0 0 0 1819244518 1297981287 233083641 1408622203 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1227Value
def ProductNode1228 : WideExact := ProductNode1227 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1228Value : ProductNode1228 = (word 1819244517 1297981287 233083641 1408622203 0 0 0 0) := by
  unfold ProductNode1228
  rw [ProductNode1227Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1819244517 1297981287 233083641 1408622203 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1819244518 1297981287 233083641 1408622203 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1228Value
def ProductNode1229 : WideExact := ProductNode1228 ^ 0
theorem ProductNode1229Value : ProductNode1229 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1229
  rw [ProductNode1228Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1229Value
def ProductNode1230 : WideExact := ProductNode1228 ^ 1
theorem ProductNode1230Value : ProductNode1230 = (word 1819244517 1297981287 233083641 1408622203 0 0 0 0) := by
  unfold ProductNode1230
  have hp := ProductNode1229Value
  change (ProductNode1228) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1228Value] at hp
  rw [ProductNode1228Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1819244517 1297981287 233083641 1408622203 0 0 0 0 1819244517 1297981287 233083641 1408622203 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1230Value
def ProductNode1231 : WideExact := ProductNode1228 ^ 2
theorem ProductNode1231Value : ProductNode1231 = (word 2105521658 912928578 2079844071 1339452199 0 0 0 0) := by
  unfold ProductNode1231
  have hp := ProductNode1230Value
  change (ProductNode1228) ^ 1 = (word 1819244517 1297981287 233083641 1408622203 0 0 0 0) at hp
  rw [ProductNode1228Value] at hp
  rw [ProductNode1228Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1819244517 1297981287 233083641 1408622203 0 0 0 0 1819244517 1297981287 233083641 1408622203 0 0 0 0 2105521658 912928578 2079844071 1339452199 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1231Value
def ProductNode1232 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1231
theorem ProductNode1232Value : ProductNode1232 = (word 2063559669 1825857156 2012204495 531420751 0 0 0 0) := by
  unfold ProductNode1232
  rw [ProductNode1231Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 2105521658 912928578 2079844071 1339452199 0 0 0 0 2063559669 1825857156 2012204495 531420751 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1232Value
def ProductNode1233 : WideExact := ProductNode1232 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1233Value : ProductNode1233 = (word 2063559668 1825857156 2012204495 531420751 0 0 0 0) := by
  unfold ProductNode1233
  rw [ProductNode1232Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 2063559668 1825857156 2012204495 531420751 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2063559669 1825857156 2012204495 531420751 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1233Value
def ProductNode1234 : WideExact := ProductNode1233 ^ 0
theorem ProductNode1234Value : ProductNode1234 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1234
  rw [ProductNode1233Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1234Value
def ProductNode1235 : WideExact := ProductNode1233 ^ 1
theorem ProductNode1235Value : ProductNode1235 = (word 2063559668 1825857156 2012204495 531420751 0 0 0 0) := by
  unfold ProductNode1235
  have hp := ProductNode1234Value
  change (ProductNode1233) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1233Value] at hp
  rw [ProductNode1233Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2063559668 1825857156 2012204495 531420751 0 0 0 0 2063559668 1825857156 2012204495 531420751 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1235Value
def ProductNode1236 : WideExact := ProductNode1233 ^ 2
theorem ProductNode1236Value : ProductNode1236 = (word 1846194203 471728221 1673092167 1947949938 0 0 0 0) := by
  unfold ProductNode1236
  have hp := ProductNode1235Value
  change (ProductNode1233) ^ 1 = (word 2063559668 1825857156 2012204495 531420751 0 0 0 0) at hp
  rw [ProductNode1233Value] at hp
  rw [ProductNode1233Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 2063559668 1825857156 2012204495 531420751 0 0 0 0 2063559668 1825857156 2012204495 531420751 0 0 0 0 1846194203 471728221 1673092167 1947949938 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1236Value
def ProductNode1237 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1236
theorem ProductNode1237Value : ProductNode1237 = (word 1544904759 943456442 1198700687 1748416229 0 0 0 0) := by
  unfold ProductNode1237
  rw [ProductNode1236Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1846194203 471728221 1673092167 1947949938 0 0 0 0 1544904759 943456442 1198700687 1748416229 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1237Value
def ProductNode1238 : WideExact := ProductNode1237 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1238Value : ProductNode1238 = (word 1544904758 943456442 1198700687 1748416229 0 0 0 0) := by
  unfold ProductNode1238
  rw [ProductNode1237Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1544904758 943456442 1198700687 1748416229 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1544904759 943456442 1198700687 1748416229 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1238Value
def ProductNode1239 : WideExact := ProductNode1238 ^ 0
theorem ProductNode1239Value : ProductNode1239 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1239
  rw [ProductNode1238Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1239Value
def ProductNode1240 : WideExact := ProductNode1238 ^ 1
theorem ProductNode1240Value : ProductNode1240 = (word 1544904758 943456442 1198700687 1748416229 0 0 0 0) := by
  unfold ProductNode1240
  have hp := ProductNode1239Value
  change (ProductNode1238) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1238Value] at hp
  rw [ProductNode1238Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1544904758 943456442 1198700687 1748416229 0 0 0 0 1544904758 943456442 1198700687 1748416229 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1240Value
def ProductNode1241 : WideExact := ProductNode1238 ^ 2
theorem ProductNode1241Value : ProductNode1241 = (word 1499554980 203359024 1856538983 1413999562 0 0 0 0) := by
  unfold ProductNode1241
  have hp := ProductNode1240Value
  change (ProductNode1238) ^ 1 = (word 1544904758 943456442 1198700687 1748416229 0 0 0 0) at hp
  rw [ProductNode1238Value] at hp
  rw [ProductNode1238Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1544904758 943456442 1198700687 1748416229 0 0 0 0 1544904758 943456442 1198700687 1748416229 0 0 0 0 1499554980 203359024 1856538983 1413999562 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1241Value
def ProductNode1242 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1241
theorem ProductNode1242Value : ProductNode1242 = (word 851626313 406718048 1565594319 680515477 0 0 0 0) := by
  unfold ProductNode1242
  rw [ProductNode1241Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1499554980 203359024 1856538983 1413999562 0 0 0 0 851626313 406718048 1565594319 680515477 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1242Value
def ProductNode1243 : WideExact := ProductNode1242 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1243Value : ProductNode1243 = (word 851626312 406718048 1565594319 680515477 0 0 0 0) := by
  unfold ProductNode1243
  rw [ProductNode1242Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 851626312 406718048 1565594319 680515477 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 851626313 406718048 1565594319 680515477 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1243Value
def ProductNode1244 : WideExact := ProductNode1243 ^ 0
theorem ProductNode1244Value : ProductNode1244 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1244
  rw [ProductNode1243Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1244Value
def ProductNode1245 : WideExact := ProductNode1243 ^ 1
theorem ProductNode1245Value : ProductNode1245 = (word 851626312 406718048 1565594319 680515477 0 0 0 0) := by
  unfold ProductNode1245
  have hp := ProductNode1244Value
  change (ProductNode1243) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1243Value] at hp
  rw [ProductNode1243Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 851626312 406718048 1565594319 680515477 0 0 0 0 851626312 406718048 1565594319 680515477 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1245Value
def ProductNode1246 : WideExact := ProductNode1243 ^ 2
theorem ProductNode1246Value : ProductNode1246 = (word 1526511919 635973784 1599934563 482195447 0 0 0 0) := by
  unfold ProductNode1246
  have hp := ProductNode1245Value
  change (ProductNode1243) ^ 1 = (word 851626312 406718048 1565594319 680515477 0 0 0 0) at hp
  rw [ProductNode1243Value] at hp
  rw [ProductNode1243Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 851626312 406718048 1565594319 680515477 0 0 0 0 851626312 406718048 1565594319 680515477 0 0 0 0 1526511919 635973784 1599934563 482195447 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1246Value
def ProductNode1247 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1246
theorem ProductNode1247Value : ProductNode1247 = (word 905540191 1271947568 1052385479 964390894 0 0 0 0) := by
  unfold ProductNode1247
  rw [ProductNode1246Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1526511919 635973784 1599934563 482195447 0 0 0 0 905540191 1271947568 1052385479 964390894 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1247Value
def ProductNode1248 : WideExact := ProductNode1247 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1248Value : ProductNode1248 = (word 905540190 1271947568 1052385479 964390894 0 0 0 0) := by
  unfold ProductNode1248
  rw [ProductNode1247Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 905540190 1271947568 1052385479 964390894 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 905540191 1271947568 1052385479 964390894 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1248Value
def ProductNode1249 : WideExact := ProductNode1248 ^ 0
theorem ProductNode1249Value : ProductNode1249 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1249
  rw [ProductNode1248Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1249Value
def ProductNode1250 : WideExact := ProductNode1248 ^ 1
theorem ProductNode1250Value : ProductNode1250 = (word 905540190 1271947568 1052385479 964390894 0 0 0 0) := by
  unfold ProductNode1250
  have hp := ProductNode1249Value
  change (ProductNode1248) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1248Value] at hp
  rw [ProductNode1248Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 905540190 1271947568 1052385479 964390894 0 0 0 0 905540190 1271947568 1052385479 964390894 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1250Value
def ProductNode1251 : WideExact := ProductNode1248 ^ 2
theorem ProductNode1251Value : ProductNode1251 = (word 371540687 95537230 2146551974 1511907750 0 0 0 0) := by
  unfold ProductNode1251
  have hp := ProductNode1250Value
  change (ProductNode1248) ^ 1 = (word 905540190 1271947568 1052385479 964390894 0 0 0 0) at hp
  rw [ProductNode1248Value] at hp
  rw [ProductNode1248Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 905540190 1271947568 1052385479 964390894 0 0 0 0 905540190 1271947568 1052385479 964390894 0 0 0 0 371540687 95537230 2146551974 1511907750 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1251Value
def ProductNode1252 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1251
theorem ProductNode1252Value : ProductNode1252 = (word 743081374 191074460 2145620301 876331853 0 0 0 0) := by
  unfold ProductNode1252
  rw [ProductNode1251Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 371540687 95537230 2146551974 1511907750 0 0 0 0 743081374 191074460 2145620301 876331853 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1252Value
def ProductNode1253 : WideExact := ProductNode1252 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1253Value : ProductNode1253 = (word 743081373 191074460 2145620301 876331853 0 0 0 0) := by
  unfold ProductNode1253
  rw [ProductNode1252Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 743081373 191074460 2145620301 876331853 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 743081374 191074460 2145620301 876331853 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1253Value
def ProductNode1254 : WideExact := ProductNode1253 ^ 0
theorem ProductNode1254Value : ProductNode1254 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1254
  rw [ProductNode1253Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1254Value
def ProductNode1255 : WideExact := ProductNode1253 ^ 1
theorem ProductNode1255Value : ProductNode1255 = (word 743081373 191074460 2145620301 876331853 0 0 0 0) := by
  unfold ProductNode1255
  have hp := ProductNode1254Value
  change (ProductNode1253) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1253Value] at hp
  rw [ProductNode1253Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 743081373 191074460 2145620301 876331853 0 0 0 0 743081373 191074460 2145620301 876331853 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1255Value
def ProductNode1256 : WideExact := ProductNode1253 ^ 2
theorem ProductNode1256Value : ProductNode1256 = (word 240807016 766617820 163146389 637877931 0 0 0 0) := by
  unfold ProductNode1256
  have hp := ProductNode1255Value
  change (ProductNode1253) ^ 1 = (word 743081373 191074460 2145620301 876331853 0 0 0 0) at hp
  rw [ProductNode1253Value] at hp
  rw [ProductNode1253Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 743081373 191074460 2145620301 876331853 0 0 0 0 743081373 191074460 2145620301 876331853 0 0 0 0 240807016 766617820 163146389 637877931 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1256Value
def ProductNode1257 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1256
theorem ProductNode1257Value : ProductNode1257 = (word 481614032 1533235640 326292778 1275755862 0 0 0 0) := by
  unfold ProductNode1257
  rw [ProductNode1256Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 240807016 766617820 163146389 637877931 0 0 0 0 481614032 1533235640 326292778 1275755862 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1257Value
def ProductNode1258 : WideExact := ProductNode1257 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1258Value : ProductNode1258 = (word 481614031 1533235640 326292778 1275755862 0 0 0 0) := by
  unfold ProductNode1258
  rw [ProductNode1257Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 481614031 1533235640 326292778 1275755862 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 481614032 1533235640 326292778 1275755862 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1258Value
def ProductNode1259 : WideExact := ProductNode1221 * ProductNode1223
theorem ProductNode1259Value : ProductNode1259 = (word 656618490 1007139118 1663934759 207743399 0 0 0 0) := by
  unfold ProductNode1259
  rw [ProductNode1221Value,ProductNode1223Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1268429084 1569316666 1417636065 672677893 0 0 0 0 671314189 638456583 6622410 227315206 0 0 0 0 656618490 1007139118 1663934759 207743399 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1259Value
def ProductNode1260 : WideExact := ProductNode1223 * ProductNode0761
theorem ProductNode1260Value : ProductNode1260 = (word 124148012 1518975740 1156092469 2054358143 511087628 1335613364 289298672 1933116060) := by
  unfold ProductNode1260
  rw [ProductNode1223Value,ProductNode0761Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 671314189 638456583 6622410 227315206 0 0 0 0 1334999239 990956020 1916508451 1378833822 678269772 363014294 1614212385 1347683965 124148012 1518975740 1156092469 2054358143 511087628 1335613364 289298672 1933116060
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1260Value
def ProductNode1261 : WideExact := ProductNode1221 * ProductNode0760
theorem ProductNode1261Value : ProductNode1261 = (word 537391768 2031411028 1736788628 1945813079 1726653565 1901358282 334270967 1861634) := by
  unfold ProductNode1261
  rw [ProductNode1221Value,ProductNode0760Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1268429084 1569316666 1417636065 672677893 0 0 0 0 1744674869 445774812 204632107 744441728 1542353363 357997795 565234927 253761519 537391768 2031411028 1736788628 1945813079 1726653565 1901358282 334270967 1861634
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1261Value
def ProductNode1262 : WideExact := ProductNode1259 * ProductNode0759
theorem ProductNode1262Value : ProductNode1262 = (word 1017518692 1093731435 200482742 2018695430 1113526471 1214623217 1881936721 404649475) := by
  unfold ProductNode1262
  rw [ProductNode1259Value,ProductNode0759Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 656618490 1007139118 1663934759 207743399 0 0 0 0 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953 1017518692 1093731435 200482742 2018695430 1113526471 1214623217 1881936721 404649475
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1262Value
def ProductNode1263 : WideExact := ProductNode1262 + (word 0 0 0 0 0 0 0 0)
theorem ProductNode1263Value : ProductNode1263 = (word 1017518692 1093731435 200482742 2018695430 1113526471 1214623217 1881936721 404649475) := by
  unfold ProductNode1263
  rw [ProductNode1262Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode1263Value
def ProductNode1264 : WideExact := ProductNode1261 + ProductNode1263
theorem ProductNode1264Value : ProductNode1264 = (word 1554910460 977658816 1937271370 1817024862 692696389 968497852 68724041 406511109) := by
  unfold ProductNode1264
  rw [ProductNode1261Value,ProductNode1263Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 537391768 2031411028 1736788628 1945813079 1726653565 1901358282 334270967 1861634 1 0 0 0 0 0 0 0 1017518692 1093731435 200482742 2018695430 1113526471 1214623217 1881936721 404649475 1554910460 977658816 1937271370 1817024862 692696389 968497852 68724041 406511109
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1264Value
def ProductNode1265 : WideExact := ProductNode1260 + ProductNode1264
theorem ProductNode1265Value : ProductNode1265 = (word 1679058472 349150909 945880192 1723899358 1203784017 156627569 358022713 192143522) := by
  unfold ProductNode1265
  rw [ProductNode1260Value,ProductNode1264Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 124148012 1518975740 1156092469 2054358143 511087628 1335613364 289298672 1933116060 1 0 0 0 0 0 0 0 1554910460 977658816 1937271370 1817024862 692696389 968497852 68724041 406511109 1679058472 349150909 945880192 1723899358 1203784017 156627569 358022713 192143522
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1265Value
def ProductNode1266 : WideExact := ProductNode1160 + ProductNode1265
theorem ProductNode1266Value : ProductNode1266 = (word 1679058473 349150909 945880192 1723899358 1203784017 156627569 358022713 192143522) := by
  unfold ProductNode1266
  rw [ProductNode1160Value,ProductNode1265Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1679058472 349150909 945880192 1723899358 1203784017 156627569 358022713 192143522 1679058473 349150909 945880192 1723899358 1203784017 156627569 358022713 192143522
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1266Value
def ProductNode1267 : WideExact := (AspisR1.RoundPairing.quarter) * ProductNode1266
theorem ProductNode1267Value : ProductNode1267 = (word 956635530 624158639 236470048 1504716663 837816916 576027804 626376590 1121777704) := by
  unfold ProductNode1267
  rw [QuarterValue,ProductNode1266Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 536870912 0 0 0 0 0 0 0 1679058473 349150909 945880192 1723899358 1203784017 156627569 358022713 192143522 956635530 624158639 236470048 1504716663 837816916 576027804 626376590 1121777704
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1267Value
def ProductNode1268 : WideExact := ProductNode1228 * ProductNode1233
theorem ProductNode1268Value : ProductNode1268 = (word 1956780456 2115018379 1493223301 1169205985 0 0 0 0) := by
  unfold ProductNode1268
  rw [ProductNode1228Value,ProductNode1233Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1819244517 1297981287 233083641 1408622203 0 0 0 0 2063559668 1825857156 2012204495 531420751 0 0 0 0 1956780456 2115018379 1493223301 1169205985 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1268Value
def ProductNode1269 : WideExact := ProductNode1228 * ProductNode0772
theorem ProductNode1269Value : ProductNode1269 = (word 231651016 2085112451 2106525351 2119403985 1933774992 1378652022 611427032 1950948244) := by
  unfold ProductNode1269
  rw [ProductNode1228Value,ProductNode0772Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1819244517 1297981287 233083641 1408622203 0 0 0 0 2103074765 657664764 381191683 1347250857 1958677363 554968847 1616593492 33084383 231651016 2085112451 2106525351 2119403985 1933774992 1378652022 611427032 1950948244
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1269Value
def ProductNode1270 : WideExact := ProductNode1233 * ProductNode0771
theorem ProductNode1270Value : ProductNode1270 = (word 62978534 1328443335 1915603507 1208147652 1910386783 1030086615 260578928 725176111) := by
  unfold ProductNode1270
  rw [ProductNode1233Value,ProductNode0771Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2063559668 1825857156 2012204495 531420751 0 0 0 0 1355025309 1052374735 1869845368 294929944 454033891 71678263 353522050 972338466 62978534 1328443335 1915603507 1208147652 1910386783 1030086615 260578928 725176111
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1270Value
def ProductNode1271 : WideExact := ProductNode1268 * ProductNode0770
theorem ProductNode1271Value : ProductNode1271 = (word 586211566 730369483 1680313279 1546930996 1817377246 236427458 61752213 1265345549) := by
  unfold ProductNode1271
  rw [ProductNode1268Value,ProductNode0770Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1956780456 2115018379 1493223301 1169205985 0 0 0 0 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045 586211566 730369483 1680313279 1546930996 1817377246 236427458 61752213 1265345549
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1271Value
def ProductNode1272 : WideExact := ProductNode1271 + (word 0 0 0 0 0 0 0 0)
theorem ProductNode1272Value : ProductNode1272 = (word 586211566 730369483 1680313279 1546930996 1817377246 236427458 61752213 1265345549) := by
  unfold ProductNode1272
  rw [ProductNode1271Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode1272Value
def ProductNode1273 : WideExact := ProductNode1270 + ProductNode1272
theorem ProductNode1273Value : ProductNode1273 = (word 649190100 2058812818 1448433139 607595001 1580280382 1266514073 322331141 1990521660) := by
  unfold ProductNode1273
  rw [ProductNode1270Value,ProductNode1272Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 62978534 1328443335 1915603507 1208147652 1910386783 1030086615 260578928 725176111 1 0 0 0 0 0 0 0 586211566 730369483 1680313279 1546930996 1817377246 236427458 61752213 1265345549 649190100 2058812818 1448433139 607595001 1580280382 1266514073 322331141 1990521660
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1273Value
def ProductNode1274 : WideExact := ProductNode1269 + ProductNode1273
theorem ProductNode1274Value : ProductNode1274 = (word 880841116 1996441622 1407474843 579515339 1366571727 497682448 933758173 1793986257) := by
  unfold ProductNode1274
  rw [ProductNode1269Value,ProductNode1273Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 231651016 2085112451 2106525351 2119403985 1933774992 1378652022 611427032 1950948244 1 0 0 0 0 0 0 0 649190100 2058812818 1448433139 607595001 1580280382 1266514073 322331141 1990521660 880841116 1996441622 1407474843 579515339 1366571727 497682448 933758173 1793986257
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1274Value
end AspisRefine.PinnedArithmetic
