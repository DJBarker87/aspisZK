import AspisPinnedProductChunk16
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1
def ProductNode1275 : WideExact := ProductNode1236 * ProductNode1241
theorem ProductNode1275Value : ProductNode1275 = (word 2077833122 1756370799 1785976596 1238262593 0 0 0 0) := by
  unfold ProductNode1275
  rw [ProductNode1236Value,ProductNode1241Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 905540190 1271947568 1052385479 964390894 0 0 0 0 743081373 191074460 2145620301 876331853 0 0 0 0 2077833122 1756370799 1785976596 1238262593 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1275Value
def ProductNode1276 : WideExact := ProductNode0903 * ProductNode1236
theorem ProductNode1276Value : ProductNode1276 = (word 986992509 115957817 1549721730 988546811 0 0 0 0) := by
  unfold ProductNode1276
  rw [ProductNode0903Value,ProductNode1236Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1060676639 1688242967 1779444320 777283277 0 0 0 0 905540190 1271947568 1052385479 964390894 0 0 0 0 986992509 115957817 1549721730 988546811 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1276Value
def ProductNode1277 : WideExact := ProductNode0905 * ProductNode1241
theorem ProductNode1277Value : ProductNode1277 = (word 1416341457 1981168901 1452745522 1033347173 0 0 0 0) := by
  unfold ProductNode1277
  rw [ProductNode0905Value,ProductNode1241Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 945913637 115163316 1368141160 2074888470 0 0 0 0 743081373 191074460 2145620301 876331853 0 0 0 0 1416341457 1981168901 1452745522 1033347173 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1277Value
def ProductNode1278 : WideExact := ProductNode0906 * ProductNode1275
theorem ProductNode1278Value : ProductNode1278 = (word 1393211275 1230732696 1543938102 642262657 0 0 0 0) := by
  unfold ProductNode1278
  rw [ProductNode0906Value,ProductNode1275Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1964540567 73254145 1984452898 1549817137 0 0 0 0 2077833122 1756370799 1785976596 1238262593 0 0 0 0 1393211275 1230732696 1543938102 642262657 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1278Value
def ProductNode1279 : WideExact := ProductNode1278 + (word 0 0 0 0 0 0 0 0)
theorem ProductNode1279Value : ProductNode1279 = (word 1393211275 1230732696 1543938102 642262657 0 0 0 0) := by
  unfold ProductNode1279
  rw [ProductNode1278Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode1279Value
def ProductNode1280 : WideExact := ProductNode1277 + ProductNode1279
theorem ProductNode1280Value : ProductNode1280 = (word 662069085 1064417950 849199977 1675609830 0 0 0 0) := by
  unfold ProductNode1280
  rw [ProductNode1277Value,ProductNode1279Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1416341457 1981168901 1452745522 1033347173 0 0 0 0 1 0 0 0 0 0 0 0 1393211275 1230732696 1543938102 642262657 0 0 0 0 662069085 1064417950 849199977 1675609830 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1280Value
def ProductNode1281 : WideExact := ProductNode1276 + ProductNode1280
theorem ProductNode1281Value : ProductNode1281 = (word 1649061594 1180375767 251438060 516672994 0 0 0 0) := by
  unfold ProductNode1281
  rw [ProductNode1276Value,ProductNode1280Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 986992509 115957817 1549721730 988546811 0 0 0 0 1 0 0 0 0 0 0 0 662069085 1064417950 849199977 1675609830 0 0 0 0 1649061594 1180375767 251438060 516672994 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1281Value
def ProductNode1282 : WideExact := ProductNode1179 + ProductNode1281
theorem ProductNode1282Value : ProductNode1282 = (word 1972898046 1451198986 1561850623 409651404 0 0 0 0) := by
  unfold ProductNode1282
  rw [ProductNode1179Value,ProductNode1281Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 323836452 270823219 1310412563 2040462057 0 0 0 0 1 0 0 0 0 0 0 0 1649061594 1180375767 251438060 516672994 0 0 0 0 1972898046 1451198986 1561850623 409651404 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1282Value
def ProductNode1283 : WideExact := ProductNode1274 * ProductNode1282
theorem ProductNode1283Value : ProductNode1283 = (word 741374148 916910930 789856667 696464301 1881711692 1314846455 2001891897 526597387) := by
  unfold ProductNode1283
  rw [ProductNode1274Value,ProductNode1282Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2058834846 706298510 1684661329 968337201 1178108327 674822962 79711156 1753829743 1972898046 1451198986 1561850623 409651404 0 0 0 0 741374148 916910930 789856667 696464301 1881711692 1314846455 2001891897 526597387
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1283Value
def ProductNode1284 : WideExact := ProductNode1246 ^ 0
theorem ProductNode1284Value : ProductNode1284 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1284
  rw [ProductNode1246Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1284Value
def ProductNode1285 : WideExact := ProductNode1246 ^ 1
theorem ProductNode1285Value : ProductNode1285 = (word 481614031 1533235640 326292778 1275755862 0 0 0 0) := by
  unfold ProductNode1285
  have hp := ProductNode1284Value
  change (ProductNode1246) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1246Value] at hp
  rw [ProductNode1246Value]
  exact product_power (word 481614031 1533235640 326292778 1275755862 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 481614031 1533235640 326292778 1275755862 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 481614031 1533235640 326292778 1275755862 0 0 0 0 481614031 1533235640 326292778 1275755862 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1285Value
def ProductNode1286 : WideExact := ProductNode1246 ^ 2
theorem ProductNode1286Value : ProductNode1286 = (word 788432912 71812508 1136085215 1438366962 0 0 0 0) := by
  unfold ProductNode1286
  have hp := ProductNode1285Value
  change (ProductNode1246) ^ 1 = (word 481614031 1533235640 326292778 1275755862 0 0 0 0) at hp
  rw [ProductNode1246Value] at hp
  rw [ProductNode1246Value]
  exact product_power (word 481614031 1533235640 326292778 1275755862 0 0 0 0) (word 481614031 1533235640 326292778 1275755862 0 0 0 0) (word 788432912 71812508 1136085215 1438366962 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 481614031 1533235640 326292778 1275755862 0 0 0 0 481614031 1533235640 326292778 1275755862 0 0 0 0 788432912 71812508 1136085215 1438366962 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1286Value
def ProductNode1287 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1286
theorem ProductNode1287Value : ProductNode1287 = (word 1576865824 143625016 124686783 729250277 0 0 0 0) := by
  unfold ProductNode1287
  rw [ProductNode1286Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 788432912 71812508 1136085215 1438366962 0 0 0 0 1576865824 143625016 124686783 729250277 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1287Value
def ProductNode1288 : WideExact := ProductNode1287 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1288Value : ProductNode1288 = (word 1576865823 143625016 124686783 729250277 0 0 0 0) := by
  unfold ProductNode1288
  rw [ProductNode1287Value]
  exact product_sub (word 1576865824 143625016 124686783 729250277 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1576865823 143625016 124686783 729250277 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1576865823 143625016 124686783 729250277 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1576865824 143625016 124686783 729250277 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1288Value
def ProductNode1289 : WideExact := ProductNode1246 * ProductNode1288
theorem ProductNode1289Value : ProductNode1289 = (word 1168664605 833073240 1859796045 159896416 0 0 0 0) := by
  unfold ProductNode1289
  rw [ProductNode1246Value,ProductNode1288Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 481614031 1533235640 326292778 1275755862 0 0 0 0 1576865823 143625016 124686783 729250277 0 0 0 0 1168664605 833073240 1859796045 159896416 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1289Value
def ProductNode1290 : WideExact := ProductNode0038 * ProductNode1246
theorem ProductNode1290Value : ProductNode1290 = (word 506816921 610692593 948913069 784650361 0 0 0 0) := by
  unfold ProductNode1290
  rw [ProductNode0038Value,ProductNode1246Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1391948925 1359646253 1332623366 2021251234 0 0 0 0 481614031 1533235640 326292778 1275755862 0 0 0 0 506816921 610692593 948913069 784650361 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1290Value
def ProductNode1291 : WideExact := ProductNode0070 * ProductNode1288
theorem ProductNode1291Value : ProductNode1291 = (word 1901843164 31049298 1515212183 1969097151 0 0 0 0) := by
  unfold ProductNode1291
  rw [ProductNode0070Value,ProductNode1288Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 488134743 282955627 892637400 1526782280 0 0 0 0 1576865823 143625016 124686783 729250277 0 0 0 0 1901843164 31049298 1515212183 1969097151 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1291Value
def ProductNode1292 : WideExact := ProductNode0101 * ProductNode1289
theorem ProductNode1292Value : ProductNode1292 = (word 966598286 83533841 2125314359 1770214596 0 0 0 0) := by
  unfold ProductNode1292
  rw [ProductNode0101Value,ProductNode1289Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 151719597 1222658002 1976304239 1336351868 0 0 0 0 1168664605 833073240 1859796045 159896416 0 0 0 0 966598286 83533841 2125314359 1770214596 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1292Value
def ProductNode1293 : WideExact := ProductNode1292 + (word 0 0 0 0 0 0 0 0)
theorem ProductNode1293Value : ProductNode1293 = (word 966598286 83533841 2125314359 1770214596 0 0 0 0) := by
  unfold ProductNode1293
  rw [ProductNode1292Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode1293Value
def ProductNode1294 : WideExact := ProductNode1291 + ProductNode1293
theorem ProductNode1294Value : ProductNode1294 = (word 720957803 114583139 1493042895 1591828100 0 0 0 0) := by
  unfold ProductNode1294
  rw [ProductNode1291Value,ProductNode1293Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1901843164 31049298 1515212183 1969097151 0 0 0 0 1 0 0 0 0 0 0 0 966598286 83533841 2125314359 1770214596 0 0 0 0 720957803 114583139 1493042895 1591828100 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1294Value
def ProductNode1295 : WideExact := ProductNode1290 + ProductNode1294
theorem ProductNode1295Value : ProductNode1295 = (word 1227774724 725275732 294472317 228994814 0 0 0 0) := by
  unfold ProductNode1295
  rw [ProductNode1290Value,ProductNode1294Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 506816921 610692593 948913069 784650361 0 0 0 0 1 0 0 0 0 0 0 0 720957803 114583139 1493042895 1591828100 0 0 0 0 1227774724 725275732 294472317 228994814 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1295Value
def ProductNode1296 : WideExact := ProductNode1194 + ProductNode1295
theorem ProductNode1296Value : ProductNode1296 = (word 1343455107 7499497 387874606 1787060373 0 0 0 0) := by
  unfold ProductNode1296
  rw [ProductNode1194Value,ProductNode1295Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 115680383 1429707412 93402289 1558065559 0 0 0 0 1 0 0 0 0 0 0 0 1227774724 725275732 294472317 228994814 0 0 0 0 1343455107 7499497 387874606 1787060373 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1296Value
def ProductNode1297 : WideExact := ProductNode1283 * ProductNode1296
theorem ProductNode1297Value : ProductNode1297 = (word 317925912 2066494417 695588736 552340446 37782572 112784531 128927454 786959667) := by
  unfold ProductNode1297
  rw [ProductNode1283Value,ProductNode1296Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 741374148 916910930 789856667 696464301 1881711692 1314846455 2001891897 526597387 1343455107 7499497 387874606 1787060373 0 0 0 0 317925912 2066494417 695588736 552340446 37782572 112784531 128927454 786959667
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1297Value
def ProductNode1298 : WideExact := (PinnedKappa) ^ 0
theorem ProductNode1298Value : ProductNode1298 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1298
  rw [show (PinnedKappa) = (word 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710) from rfl]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1298Value
def ProductNode1299 : WideExact := ProductNode1298 * ProductNode0796
theorem ProductNode1299Value : ProductNode1299 = (word 793925374 804641596 1306258925 489695700 2058768131 926123619 1735755969 95784341) := by
  unfold ProductNode1299
  rw [ProductNode1298Value,ProductNode0796Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_left _
#print axioms ProductNode1299Value
def ProductNode1300 : WideExact := (PinnedKappa) ^ 1
theorem ProductNode1300Value : ProductNode1300 = (word 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710) := by
  unfold ProductNode1300
  have hp := ProductNode1298Value
  change (PinnedKappa) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [show (PinnedKappa) = (word 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710) from rfl]
  exact product_power (word 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710) (word 1 0 0 0 0 0 0 0) (word 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1300Value
def ProductNode1301 : WideExact := ProductNode1300 * ProductNode0924
theorem ProductNode1301Value : ProductNode1301 = (word 1698080741 1672282184 1475567676 1739156980 1815962144 2023742885 1300657483 1677707261) := by
  unfold ProductNode1301
  rw [ProductNode1300Value,ProductNode0924Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710 1778248909 1276136968 1880744395 1477113866 1195540652 333424544 1090429075 384153675 1698080741 1672282184 1475567676 1739156980 1815962144 2023742885 1300657483 1677707261
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1301Value
def ProductNode1302 : WideExact := (PinnedKappa) ^ 2
theorem ProductNode1302Value : ProductNode1302 = (word 824686289 1025753762 1937672157 211711980 2017331347 232840913 626359856 1778539501) := by
  unfold ProductNode1302
  have hp := ProductNode1300Value
  change (PinnedKappa) ^ 1 = (word 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710) at hp
  change (word 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710) ^ 1 = (word 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710) at hp
  rw [show (PinnedKappa) = (word 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710) from rfl]
  exact product_power (word 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710) (word 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710) (word 824686289 1025753762 1937672157 211711980 2017331347 232840913 626359856 1778539501) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710 824686289 1025753762 1937672157 211711980 2017331347 232840913 626359856 1778539501
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1302Value
def ProductNode1303 : WideExact := ProductNode1302 * ProductNode1000
theorem ProductNode1303Value : ProductNode1303 = (word 760123411 155052706 1181725485 1774562622 2120865264 966665834 2024048218 1116305381) := by
  unfold ProductNode1303
  rw [ProductNode1302Value,ProductNode1000Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 824686289 1025753762 1937672157 211711980 2017331347 232840913 626359856 1778539501 438586985 2029705341 1592642961 662148042 1304583005 2115728508 1386004795 865409881 760123411 155052706 1181725485 1774562622 2120865264 966665834 2024048218 1116305381
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1303Value
def ProductNode1304 : WideExact := (PinnedKappa) ^ 3
theorem ProductNode1304Value : ProductNode1304 = (word 1951971823 650291055 1777686002 1022167563 975104531 1677719123 1182949718 1422218001) := by
  unfold ProductNode1304
  have hp := ProductNode1302Value
  change (PinnedKappa) ^ 2 = (word 824686289 1025753762 1937672157 211711980 2017331347 232840913 626359856 1778539501) at hp
  change (word 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710) ^ 2 = (word 824686289 1025753762 1937672157 211711980 2017331347 232840913 626359856 1778539501) at hp
  rw [show (PinnedKappa) = (word 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710) from rfl]
  exact product_power (word 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710) (word 824686289 1025753762 1937672157 211711980 2017331347 232840913 626359856 1778539501) (word 1951971823 650291055 1777686002 1022167563 975104531 1677719123 1182949718 1422218001) 2 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 824686289 1025753762 1937672157 211711980 2017331347 232840913 626359856 1778539501 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710 1951971823 650291055 1777686002 1022167563 975104531 1677719123 1182949718 1422218001
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1304Value
def ProductNode1305 : WideExact := ProductNode1304 * ProductNode1014
theorem ProductNode1305Value : ProductNode1305 = (word 1029679741 440429627 328615109 331987575 211174801 1748844784 1678497253 309445575) := by
  unfold ProductNode1305
  rw [ProductNode1304Value,ProductNode1014Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1951971823 650291055 1777686002 1022167563 975104531 1677719123 1182949718 1422218001 886180234 2028517404 633782827 649256154 1006339471 2092925358 1196870922 1088736211 1029679741 440429627 328615109 331987575 211174801 1748844784 1678497253 309445575
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1305Value
def ProductNode1306 : WideExact := (PinnedKappa) ^ 4
theorem ProductNode1306Value : ProductNode1306 = (word 1050784152 323669567 276643839 751879321 651713944 1230072155 1430996174 33157484) := by
  unfold ProductNode1306
  have hp := ProductNode1304Value
  change (PinnedKappa) ^ 3 = (word 1951971823 650291055 1777686002 1022167563 975104531 1677719123 1182949718 1422218001) at hp
  change (word 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710) ^ 3 = (word 1951971823 650291055 1777686002 1022167563 975104531 1677719123 1182949718 1422218001) at hp
  rw [show (PinnedKappa) = (word 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710) from rfl]
  exact product_power (word 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710) (word 1951971823 650291055 1777686002 1022167563 975104531 1677719123 1182949718 1422218001) (word 1050784152 323669567 276643839 751879321 651713944 1230072155 1430996174 33157484) 3 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1951971823 650291055 1777686002 1022167563 975104531 1677719123 1182949718 1422218001 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710 1050784152 323669567 276643839 751879321 651713944 1230072155 1430996174 33157484
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1306Value
def ProductNode1307 : WideExact := ProductNode1306 * ProductNode1102
theorem ProductNode1307Value : ProductNode1307 = (word 679735995 76172922 1212624886 1299213132 582031588 1774454179 907952549 2015324516) := by
  unfold ProductNode1307
  rw [ProductNode1306Value,ProductNode1102Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1050784152 323669567 276643839 751879321 651713944 1230072155 1430996174 33157484 1264356999 502806442 494093810 964051768 1646419529 1297586245 1442343740 1926504060 679735995 76172922 1212624886 1299213132 582031588 1774454179 907952549 2015324516
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1307Value
def ProductNode1308 : WideExact := (PinnedKappa) ^ 5
theorem ProductNode1308Value : ProductNode1308 = (word 369834950 1666888910 433530726 1644163523 1642706630 1725362371 479001281 815785286) := by
  unfold ProductNode1308
  have hp := ProductNode1306Value
  change (PinnedKappa) ^ 4 = (word 1050784152 323669567 276643839 751879321 651713944 1230072155 1430996174 33157484) at hp
  change (word 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710) ^ 4 = (word 1050784152 323669567 276643839 751879321 651713944 1230072155 1430996174 33157484) at hp
  rw [show (PinnedKappa) = (word 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710) from rfl]
  exact product_power (word 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710) (word 1050784152 323669567 276643839 751879321 651713944 1230072155 1430996174 33157484) (word 369834950 1666888910 433530726 1644163523 1642706630 1725362371 479001281 815785286) 4 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1050784152 323669567 276643839 751879321 651713944 1230072155 1430996174 33157484 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710 369834950 1666888910 433530726 1644163523 1642706630 1725362371 479001281 815785286
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1308Value
def ProductNode1309 : WideExact := ProductNode1308 * ProductNode1202
theorem ProductNode1309Value : ProductNode1309 = (word 1953242592 2147384789 871425880 1813569676 1398314108 1502820103 1351565465 1390959042) := by
  unfold ProductNode1309
  rw [ProductNode1308Value,ProductNode1202Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 369834950 1666888910 433530726 1644163523 1642706630 1725362371 479001281 815785286 1070292489 1179038181 1692590227 209436612 1023135893 1132698572 47793439 705413453 1953242592 2147384789 871425880 1813569676 1398314108 1502820103 1351565465 1390959042
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1309Value
def ProductNode1310 : WideExact := (PinnedKappa) ^ 6
theorem ProductNode1310Value : ProductNode1310 = (word 886050374 666684981 1361255986 1512383633 1551723175 1315586100 1295095775 1086800852) := by
  unfold ProductNode1310
  have hp := ProductNode1308Value
  change (PinnedKappa) ^ 5 = (word 369834950 1666888910 433530726 1644163523 1642706630 1725362371 479001281 815785286) at hp
  change (word 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710) ^ 5 = (word 369834950 1666888910 433530726 1644163523 1642706630 1725362371 479001281 815785286) at hp
  rw [show (PinnedKappa) = (word 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710) from rfl]
  exact product_power (word 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710) (word 369834950 1666888910 433530726 1644163523 1642706630 1725362371 479001281 815785286) (word 886050374 666684981 1361255986 1512383633 1551723175 1315586100 1295095775 1086800852) 5 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 369834950 1666888910 433530726 1644163523 1642706630 1725362371 479001281 815785286 275474810 742230543 1018283652 1332735673 44220908 33878285 1347460269 2085990710 886050374 666684981 1361255986 1512383633 1551723175 1315586100 1295095775 1086800852
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1310Value
def ProductNode1311 : WideExact := ProductNode1310 * ProductNode1297
theorem ProductNode1311Value : ProductNode1311 = (word 1245990295 2081837015 1009861337 2127740818 1782272017 230066488 1330942852 808612118) := by
  unfold ProductNode1311
  rw [ProductNode1310Value,ProductNode1297Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 886050374 666684981 1361255986 1512383633 1551723175 1315586100 1295095775 1086800852 317925912 2066494417 695588736 552340446 37782572 112784531 128927454 786959667 1245990295 2081837015 1009861337 2127740818 1782272017 230066488 1330942852 808612118
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1311Value
def ProductNode1312 : WideExact := ProductNode1311 + (word 0 0 0 0 0 0 0 0)
theorem ProductNode1312Value : ProductNode1312 = (word 1245990295 2081837015 1009861337 2127740818 1782272017 230066488 1330942852 808612118) := by
  unfold ProductNode1312
  rw [ProductNode1311Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode1312Value
def ProductNode1313 : WideExact := ProductNode1309 + ProductNode1312
theorem ProductNode1313Value : ProductNode1313 = (word 1051749240 2081738157 1881287217 1793826847 1033102478 1732886591 535024670 52087513) := by
  unfold ProductNode1313
  rw [ProductNode1309Value,ProductNode1312Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1953242592 2147384789 871425880 1813569676 1398314108 1502820103 1351565465 1390959042 1 0 0 0 0 0 0 0 1245990295 2081837015 1009861337 2127740818 1782272017 230066488 1330942852 808612118 1051749240 2081738157 1881287217 1793826847 1033102478 1732886591 535024670 52087513
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1313Value
def ProductNode1314 : WideExact := ProductNode1307 + ProductNode1313
theorem ProductNode1314Value : ProductNode1314 = (word 1731485235 10427432 946428456 945556332 1615134066 1359857123 1442977219 2067412029) := by
  unfold ProductNode1314
  rw [ProductNode1307Value,ProductNode1313Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 679735995 76172922 1212624886 1299213132 582031588 1774454179 907952549 2015324516 1 0 0 0 0 0 0 0 1051749240 2081738157 1881287217 1793826847 1033102478 1732886591 535024670 52087513 1731485235 10427432 946428456 945556332 1615134066 1359857123 1442977219 2067412029
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1314Value
def ProductNode1315 : WideExact := ProductNode1305 + ProductNode1314
theorem ProductNode1315Value : ProductNode1315 = (word 613681329 450857059 1275043565 1277543907 1826308867 961218260 973990825 229373957) := by
  unfold ProductNode1315
  rw [ProductNode1305Value,ProductNode1314Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1029679741 440429627 328615109 331987575 211174801 1748844784 1678497253 309445575 1 0 0 0 0 0 0 0 1731485235 10427432 946428456 945556332 1615134066 1359857123 1442977219 2067412029 613681329 450857059 1275043565 1277543907 1826308867 961218260 973990825 229373957
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1315Value
def ProductNode1316 : WideExact := ProductNode1303 + ProductNode1315
theorem ProductNode1316Value : ProductNode1316 = (word 1373804740 605909765 309285403 904622882 1799690484 1927884094 850555396 1345679338) := by
  unfold ProductNode1316
  rw [ProductNode1303Value,ProductNode1315Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 760123411 155052706 1181725485 1774562622 2120865264 966665834 2024048218 1116305381 1 0 0 0 0 0 0 0 613681329 450857059 1275043565 1277543907 1826308867 961218260 973990825 229373957 1373804740 605909765 309285403 904622882 1799690484 1927884094 850555396 1345679338
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1316Value
def ProductNode1317 : WideExact := ProductNode1301 + ProductNode1316
theorem ProductNode1317Value : ProductNode1317 = (word 924401834 130708302 1784853079 496296215 1468168981 1804143332 3729232 875902952) := by
  unfold ProductNode1317
  rw [ProductNode1301Value,ProductNode1316Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1698080741 1672282184 1475567676 1739156980 1815962144 2023742885 1300657483 1677707261 1 0 0 0 0 0 0 0 1373804740 605909765 309285403 904622882 1799690484 1927884094 850555396 1345679338 924401834 130708302 1784853079 496296215 1468168981 1804143332 3729232 875902952
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1317Value
def ProductNode1318 : WideExact := ProductNode1299 + ProductNode1317
theorem ProductNode1318Value : ProductNode1318 = (word 1718327208 935349898 943628357 985991915 1379453465 582783304 1739485201 971687293) := by
  unfold ProductNode1318
  rw [ProductNode1299Value,ProductNode1317Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 793925374 804641596 1306258925 489695700 2058768131 926123619 1735755969 95784341 1 0 0 0 0 0 0 0 924401834 130708302 1784853079 496296215 1468168981 1804143332 3729232 875902952 1718327208 935349898 943628357 985991915 1379453465 582783304 1739485201 971687293
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1318Value
def ProductNode1319 : WideExact := (word 1330212365 0 0 0 0 0 0 0) ^ 0
theorem ProductNode1319Value : ProductNode1319 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1319
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1319Value
def ProductNode1320 : WideExact := (word 1330212365 0 0 0 0 0 0 0) ^ 1
theorem ProductNode1320Value : ProductNode1320 = (word 1330212365 0 0 0 0 0 0 0) := by
  unfold ProductNode1320
  have hp := ProductNode1319Value
  change ((word 1330212365 0 0 0 0 0 0 0)) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 1330212365 0 0 0 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  exact product_power (word 1330212365 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1330212365 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1330212365 0 0 0 0 0 0 0 1330212365 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1320Value
def ProductNode1321 : WideExact := (word 1330212365 0 0 0 0 0 0 0) ^ 2
theorem ProductNode1321Value : ProductNode1321 = (word 701889185 0 0 0 0 0 0 0) := by
  unfold ProductNode1321
  have hp := ProductNode1320Value
  change ((word 1330212365 0 0 0 0 0 0 0)) ^ 1 = (word 1330212365 0 0 0 0 0 0 0) at hp
  change (word 1330212365 0 0 0 0 0 0 0) ^ 1 = (word 1330212365 0 0 0 0 0 0 0) at hp
  exact product_power (word 1330212365 0 0 0 0 0 0 0) (word 1330212365 0 0 0 0 0 0 0) (word 701889185 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1330212365 0 0 0 0 0 0 0 1330212365 0 0 0 0 0 0 0 701889185 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1321Value
def ProductNode1322 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1321
theorem ProductNode1322Value : ProductNode1322 = (word 1403778370 0 0 0 0 0 0 0) := by
  unfold ProductNode1322
  rw [ProductNode1321Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 701889185 0 0 0 0 0 0 0 1403778370 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1322Value
def ProductNode1323 : WideExact := ProductNode1322 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1323Value : ProductNode1323 = (word 1403778369 0 0 0 0 0 0 0) := by
  unfold ProductNode1323
  rw [ProductNode1322Value]
  exact product_sub (word 1403778370 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1403778369 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1403778369 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1403778370 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1323Value
def ProductNode1324 : WideExact := ProductNode1323 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1324Value : ProductNode1324 = (word 1403778368 0 0 0 0 0 0 0) := by
  unfold ProductNode1324
  rw [ProductNode1323Value]
  exact product_sub (word 1403778369 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1403778368 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1403778368 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1403778369 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1324Value
def ProductNode1325 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode1324
theorem ProductNode1325Value : ProductNode1325 = (word 2137064383 2139239072 1579127914 1045366116 0 0 0 0) := by
  unfold ProductNode1325
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode1324Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 1403778368 0 0 0 0 0 0 0 2137064383 2139239072 1579127914 1045366116 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1325Value
def ProductNode1326 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1325
theorem ProductNode1326Value : ProductNode1326 = (word 2137064384 2139239072 1579127914 1045366116 0 0 0 0) := by
  unfold ProductNode1326
  rw [ProductNode1325Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2137064383 2139239072 1579127914 1045366116 0 0 0 0 2137064384 2139239072 1579127914 1045366116 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1326Value
def ProductNode1327 : WideExact := ProductNode1323 ^ 0
theorem ProductNode1327Value : ProductNode1327 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1327
  rw [ProductNode1323Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1327Value
def ProductNode1328 : WideExact := ProductNode1323 ^ 1
theorem ProductNode1328Value : ProductNode1328 = (word 1403778369 0 0 0 0 0 0 0) := by
  unfold ProductNode1328
  have hp := ProductNode1327Value
  change (ProductNode1323) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1323Value] at hp
  rw [ProductNode1323Value]
  exact product_power (word 1403778369 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1403778369 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1403778369 0 0 0 0 0 0 0 1403778369 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1328Value
def ProductNode1329 : WideExact := ProductNode1323 ^ 2
theorem ProductNode1329Value : ProductNode1329 = (word 1820156820 0 0 0 0 0 0 0) := by
  unfold ProductNode1329
  have hp := ProductNode1328Value
  change (ProductNode1323) ^ 1 = (word 1403778369 0 0 0 0 0 0 0) at hp
  rw [ProductNode1323Value] at hp
  rw [ProductNode1323Value]
  exact product_power (word 1403778369 0 0 0 0 0 0 0) (word 1403778369 0 0 0 0 0 0 0) (word 1820156820 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1403778369 0 0 0 0 0 0 0 1403778369 0 0 0 0 0 0 0 1820156820 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1329Value
def ProductNode1330 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1329
theorem ProductNode1330Value : ProductNode1330 = (word 1492829993 0 0 0 0 0 0 0) := by
  unfold ProductNode1330
  rw [ProductNode1329Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1820156820 0 0 0 0 0 0 0 1492829993 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1330Value
def ProductNode1331 : WideExact := ProductNode1330 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1331Value : ProductNode1331 = (word 1492829992 0 0 0 0 0 0 0) := by
  unfold ProductNode1331
  rw [ProductNode1330Value]
  exact product_sub (word 1492829993 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1492829992 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1492829992 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1492829993 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1331Value
def ProductNode1332 : WideExact := ProductNode1331 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1332Value : ProductNode1332 = (word 1492829991 0 0 0 0 0 0 0) := by
  unfold ProductNode1332
  rw [ProductNode1331Value]
  exact product_sub (word 1492829992 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1492829991 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1492829991 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1492829992 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1332Value
def ProductNode1333 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode1332
theorem ProductNode1333Value : ProductNode1333 = (word 1538389464 598912727 1359485095 1949277101 0 0 0 0) := by
  unfold ProductNode1333
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode1332Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 1492829991 0 0 0 0 0 0 0 1538389464 598912727 1359485095 1949277101 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1333Value
def ProductNode1334 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1333
theorem ProductNode1334Value : ProductNode1334 = (word 1538389465 598912727 1359485095 1949277101 0 0 0 0) := by
  unfold ProductNode1334
  rw [ProductNode1333Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1538389464 598912727 1359485095 1949277101 0 0 0 0 1538389465 598912727 1359485095 1949277101 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1334Value
def ProductNode1335 : WideExact := ProductNode1331 ^ 0
theorem ProductNode1335Value : ProductNode1335 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1335
  rw [ProductNode1331Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1335Value
def ProductNode1336 : WideExact := ProductNode1331 ^ 1
theorem ProductNode1336Value : ProductNode1336 = (word 1492829992 0 0 0 0 0 0 0) := by
  unfold ProductNode1336
  have hp := ProductNode1335Value
  change (ProductNode1331) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1331Value] at hp
  rw [ProductNode1331Value]
  exact product_power (word 1492829992 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1492829992 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1492829992 0 0 0 0 0 0 0 1492829992 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1336Value
def ProductNode1337 : WideExact := ProductNode1331 ^ 2
theorem ProductNode1337Value : ProductNode1337 = (word 1391063914 0 0 0 0 0 0 0) := by
  unfold ProductNode1337
  have hp := ProductNode1336Value
  change (ProductNode1331) ^ 1 = (word 1492829992 0 0 0 0 0 0 0) at hp
  rw [ProductNode1331Value] at hp
  rw [ProductNode1331Value]
  exact product_power (word 1492829992 0 0 0 0 0 0 0) (word 1492829992 0 0 0 0 0 0 0) (word 1391063914 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1492829992 0 0 0 0 0 0 0 1492829992 0 0 0 0 0 0 0 1391063914 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1337Value
def ProductNode1338 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1337
theorem ProductNode1338Value : ProductNode1338 = (word 634644181 0 0 0 0 0 0 0) := by
  unfold ProductNode1338
  rw [ProductNode1337Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1391063914 0 0 0 0 0 0 0 634644181 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1338Value
def ProductNode1339 : WideExact := ProductNode1338 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1339Value : ProductNode1339 = (word 634644180 0 0 0 0 0 0 0) := by
  unfold ProductNode1339
  rw [ProductNode1338Value]
  exact product_sub (word 634644181 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 634644180 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 634644180 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 634644181 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1339Value
def ProductNode1340 : WideExact := ProductNode1339 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1340Value : ProductNode1340 = (word 634644179 0 0 0 0 0 0 0) := by
  unfold ProductNode1340
  rw [ProductNode1339Value]
  exact product_sub (word 634644180 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 634644179 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 634644179 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 634644180 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1340Value
def ProductNode1341 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode1340
theorem ProductNode1341Value : ProductNode1341 = (word 1928750115 543221629 1603153059 87360705 0 0 0 0) := by
  unfold ProductNode1341
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode1340Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 634644179 0 0 0 0 0 0 0 1928750115 543221629 1603153059 87360705 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1341Value
def ProductNode1342 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1341
theorem ProductNode1342Value : ProductNode1342 = (word 1928750116 543221629 1603153059 87360705 0 0 0 0) := by
  unfold ProductNode1342
  rw [ProductNode1341Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1928750115 543221629 1603153059 87360705 0 0 0 0 1928750116 543221629 1603153059 87360705 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1342Value
def ProductNode1343 : WideExact := ProductNode1339 ^ 0
theorem ProductNode1343Value : ProductNode1343 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1343
  rw [ProductNode1339Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1343Value
def ProductNode1344 : WideExact := ProductNode1339 ^ 1
theorem ProductNode1344Value : ProductNode1344 = (word 634644180 0 0 0 0 0 0 0) := by
  unfold ProductNode1344
  have hp := ProductNode1343Value
  change (ProductNode1339) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1339Value] at hp
  rw [ProductNode1339Value]
  exact product_power (word 634644180 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 634644180 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 634644180 0 0 0 0 0 0 0 634644180 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1344Value
def ProductNode1345 : WideExact := ProductNode1339 ^ 2
theorem ProductNode1345Value : ProductNode1345 = (word 617054159 0 0 0 0 0 0 0) := by
  unfold ProductNode1345
  have hp := ProductNode1344Value
  change (ProductNode1339) ^ 1 = (word 634644180 0 0 0 0 0 0 0) at hp
  rw [ProductNode1339Value] at hp
  rw [ProductNode1339Value]
  exact product_power (word 634644180 0 0 0 0 0 0 0) (word 634644180 0 0 0 0 0 0 0) (word 617054159 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 634644180 0 0 0 0 0 0 0 634644180 0 0 0 0 0 0 0 617054159 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1345Value
def ProductNode1346 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1345
theorem ProductNode1346Value : ProductNode1346 = (word 1234108318 0 0 0 0 0 0 0) := by
  unfold ProductNode1346
  rw [ProductNode1345Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 617054159 0 0 0 0 0 0 0 1234108318 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1346Value
def ProductNode1347 : WideExact := ProductNode1346 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1347Value : ProductNode1347 = (word 1234108317 0 0 0 0 0 0 0) := by
  unfold ProductNode1347
  rw [ProductNode1346Value]
  exact product_sub (word 1234108318 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1234108317 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1234108317 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1234108318 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1347Value
def ProductNode1348 : WideExact := ProductNode1347 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1348Value : ProductNode1348 = (word 1234108316 0 0 0 0 0 0 0) := by
  unfold ProductNode1348
  rw [ProductNode1347Value]
  exact product_sub (word 1234108317 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1234108316 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1234108316 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1234108317 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1348Value
def ProductNode1349 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode1348
theorem ProductNode1349Value : ProductNode1349 = (word 873248084 1887500916 1692919205 1071889401 0 0 0 0) := by
  unfold ProductNode1349
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode1348Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 1234108316 0 0 0 0 0 0 0 873248084 1887500916 1692919205 1071889401 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1349Value
end AspisRefine.PinnedArithmetic
