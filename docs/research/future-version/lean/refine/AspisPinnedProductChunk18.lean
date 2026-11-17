import AspisPinnedProductChunk17
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1
def ProductNode1350 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1349
theorem ProductNode1350Value : ProductNode1350 = (word 873248085 1887500916 1692919205 1071889401 0 0 0 0) := by
  unfold ProductNode1350
  rw [ProductNode1349Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 873248084 1887500916 1692919205 1071889401 0 0 0 0 873248085 1887500916 1692919205 1071889401 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1350Value
def ProductNode1351 : WideExact := ProductNode1347 ^ 0
theorem ProductNode1351Value : ProductNode1351 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1351
  rw [ProductNode1347Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1351Value
def ProductNode1352 : WideExact := ProductNode1347 ^ 1
theorem ProductNode1352Value : ProductNode1352 = (word 1234108317 0 0 0 0 0 0 0) := by
  unfold ProductNode1352
  have hp := ProductNode1351Value
  change (ProductNode1347) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1347Value] at hp
  rw [ProductNode1347Value]
  exact product_power (word 1234108317 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1234108317 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1234108317 0 0 0 0 0 0 0 1234108317 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1352Value
def ProductNode1353 : WideExact := ProductNode1347 ^ 2
theorem ProductNode1353Value : ProductNode1353 = (word 1168892313 0 0 0 0 0 0 0) := by
  unfold ProductNode1353
  have hp := ProductNode1352Value
  change (ProductNode1347) ^ 1 = (word 1234108317 0 0 0 0 0 0 0) at hp
  rw [ProductNode1347Value] at hp
  rw [ProductNode1347Value]
  exact product_power (word 1234108317 0 0 0 0 0 0 0) (word 1234108317 0 0 0 0 0 0 0) (word 1168892313 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1234108317 0 0 0 0 0 0 0 1234108317 0 0 0 0 0 0 0 1168892313 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1353Value
def ProductNode1354 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1353
theorem ProductNode1354Value : ProductNode1354 = (word 190300979 0 0 0 0 0 0 0) := by
  unfold ProductNode1354
  rw [ProductNode1353Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1168892313 0 0 0 0 0 0 0 190300979 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1354Value
def ProductNode1355 : WideExact := ProductNode1354 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1355Value : ProductNode1355 = (word 190300978 0 0 0 0 0 0 0) := by
  unfold ProductNode1355
  rw [ProductNode1354Value]
  exact product_sub (word 190300979 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 190300978 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 190300978 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 190300979 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1355Value
def ProductNode1356 : WideExact := ProductNode1355 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1356Value : ProductNode1356 = (word 190300977 0 0 0 0 0 0 0) := by
  unfold ProductNode1356
  rw [ProductNode1355Value]
  exact product_sub (word 190300978 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 190300977 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 190300977 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 190300978 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1356Value
def ProductNode1357 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode1356
theorem ProductNode1357Value : ProductNode1357 = (word 1875994195 323021191 283740865 301125988 0 0 0 0) := by
  unfold ProductNode1357
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode1356Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 190300977 0 0 0 0 0 0 0 1875994195 323021191 283740865 301125988 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1357Value
def ProductNode1358 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1357
theorem ProductNode1358Value : ProductNode1358 = (word 1875994196 323021191 283740865 301125988 0 0 0 0) := by
  unfold ProductNode1358
  rw [ProductNode1357Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1875994195 323021191 283740865 301125988 0 0 0 0 1875994196 323021191 283740865 301125988 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1358Value
def ProductNode1359 : WideExact := ProductNode1355 ^ 0
theorem ProductNode1359Value : ProductNode1359 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1359
  rw [ProductNode1355Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1359Value
def ProductNode1360 : WideExact := ProductNode1355 ^ 1
theorem ProductNode1360Value : ProductNode1360 = (word 190300978 0 0 0 0 0 0 0) := by
  unfold ProductNode1360
  have hp := ProductNode1359Value
  change (ProductNode1355) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1355Value] at hp
  rw [ProductNode1355Value]
  exact product_power (word 190300978 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 190300978 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 190300978 0 0 0 0 0 0 0 190300978 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1360Value
def ProductNode1361 : WideExact := ProductNode1355 ^ 2
theorem ProductNode1361Value : ProductNode1361 = (word 231901053 0 0 0 0 0 0 0) := by
  unfold ProductNode1361
  have hp := ProductNode1360Value
  change (ProductNode1355) ^ 1 = (word 190300978 0 0 0 0 0 0 0) at hp
  rw [ProductNode1355Value] at hp
  rw [ProductNode1355Value]
  exact product_power (word 190300978 0 0 0 0 0 0 0) (word 190300978 0 0 0 0 0 0 0) (word 231901053 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 190300978 0 0 0 0 0 0 0 190300978 0 0 0 0 0 0 0 231901053 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1361Value
def ProductNode1362 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1361
theorem ProductNode1362Value : ProductNode1362 = (word 463802106 0 0 0 0 0 0 0) := by
  unfold ProductNode1362
  rw [ProductNode1361Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 231901053 0 0 0 0 0 0 0 463802106 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1362Value
def ProductNode1363 : WideExact := ProductNode1362 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1363Value : ProductNode1363 = (word 463802105 0 0 0 0 0 0 0) := by
  unfold ProductNode1363
  rw [ProductNode1362Value]
  exact product_sub (word 463802106 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 463802105 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 463802105 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 463802106 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1363Value
def ProductNode1364 : WideExact := ProductNode1363 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1364Value : ProductNode1364 = (word 463802104 0 0 0 0 0 0 0) := by
  unfold ProductNode1364
  rw [ProductNode1363Value]
  exact product_sub (word 463802105 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 463802104 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 463802104 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 463802105 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1364Value
def ProductNode1365 : WideExact := (LiteralOpeningView.eK Final05Point) * ProductNode1364
theorem ProductNode1365Value : ProductNode1365 = (word 1002351027 241212853 1062088854 978734127 0 0 0 0) := by
  unfold ProductNode1365
  rw [show (LiteralOpeningView.eK Final05Point) = (word 639854340 1505613629 721457992 715650501 0 0 0 0) from rfl]
  rw [ProductNode1364Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 463802104 0 0 0 0 0 0 0 1002351027 241212853 1062088854 978734127 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1365Value
def ProductNode1366 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1365
theorem ProductNode1366Value : ProductNode1366 = (word 1002351028 241212853 1062088854 978734127 0 0 0 0) := by
  unfold ProductNode1366
  rw [ProductNode1365Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1002351027 241212853 1062088854 978734127 0 0 0 0 1002351028 241212853 1062088854 978734127 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1366Value
def ProductNode1367 : WideExact := ProductNode1363 ^ 0
theorem ProductNode1367Value : ProductNode1367 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1367
  rw [ProductNode1363Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1367Value
def ProductNode1368 : WideExact := ProductNode1363 ^ 1
theorem ProductNode1368Value : ProductNode1368 = (word 463802105 0 0 0 0 0 0 0) := by
  unfold ProductNode1368
  have hp := ProductNode1367Value
  change (ProductNode1363) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1363Value] at hp
  rw [ProductNode1363Value]
  exact product_power (word 463802105 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 463802105 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 463802105 0 0 0 0 0 0 0 463802105 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1368Value
def ProductNode1369 : WideExact := ProductNode1363 ^ 2
theorem ProductNode1369Value : ProductNode1369 = (word 1506977114 0 0 0 0 0 0 0) := by
  unfold ProductNode1369
  have hp := ProductNode1368Value
  change (ProductNode1363) ^ 1 = (word 463802105 0 0 0 0 0 0 0) at hp
  rw [ProductNode1363Value] at hp
  rw [ProductNode1363Value]
  exact product_power (word 463802105 0 0 0 0 0 0 0) (word 463802105 0 0 0 0 0 0 0) (word 1506977114 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 463802105 0 0 0 0 0 0 0 463802105 0 0 0 0 0 0 0 1506977114 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1369Value
def ProductNode1370 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1369
theorem ProductNode1370Value : ProductNode1370 = (word 866470581 0 0 0 0 0 0 0) := by
  unfold ProductNode1370
  rw [ProductNode1369Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1506977114 0 0 0 0 0 0 0 866470581 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1370Value
def ProductNode1371 : WideExact := ProductNode1370 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1371Value : ProductNode1371 = (word 866470580 0 0 0 0 0 0 0) := by
  unfold ProductNode1371
  rw [ProductNode1370Value]
  exact product_sub (word 866470581 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 866470580 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 866470580 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 866470581 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1371Value
def ProductNode1372 : WideExact := ProductNode1366 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode1372Value : ProductNode1372 = (word 1002351028 241212853 1062088854 978734127 0 0 0 0) := by
  unfold ProductNode1372
  rw [ProductNode1366Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode1372Value
def ProductNode1373 : WideExact := ProductNode1358 * ProductNode1372
theorem ProductNode1373Value : ProductNode1373 = (word 1592921161 156986452 1824329694 1502054303 0 0 0 0) := by
  unfold ProductNode1373
  rw [ProductNode1358Value,ProductNode1372Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1875994196 323021191 283740865 301125988 0 0 0 0 1002351028 241212853 1062088854 978734127 0 0 0 0 1592921161 156986452 1824329694 1502054303 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1373Value
def ProductNode1374 : WideExact := ProductNode1350 * ProductNode1373
theorem ProductNode1374Value : ProductNode1374 = (word 576520332 478209446 705971051 1224936710 0 0 0 0) := by
  unfold ProductNode1374
  rw [ProductNode1350Value,ProductNode1373Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 873248085 1887500916 1692919205 1071889401 0 0 0 0 1592921161 156986452 1824329694 1502054303 0 0 0 0 576520332 478209446 705971051 1224936710 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1374Value
def ProductNode1375 : WideExact := ProductNode1342 * ProductNode1374
theorem ProductNode1375Value : ProductNode1375 = (word 1827619109 520113096 992644248 63070017 0 0 0 0) := by
  unfold ProductNode1375
  rw [ProductNode1342Value,ProductNode1374Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1928750116 543221629 1603153059 87360705 0 0 0 0 576520332 478209446 705971051 1224936710 0 0 0 0 1827619109 520113096 992644248 63070017 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1375Value
def ProductNode1376 : WideExact := ProductNode1334 * ProductNode1375
theorem ProductNode1376Value : ProductNode1376 = (word 909631747 2124272200 490388443 1979913395 0 0 0 0) := by
  unfold ProductNode1376
  rw [ProductNode1334Value,ProductNode1375Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1538389465 598912727 1359485095 1949277101 0 0 0 0 1827619109 520113096 992644248 63070017 0 0 0 0 909631747 2124272200 490388443 1979913395 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1376Value
def ProductNode1377 : WideExact := ProductNode1326 * ProductNode1376
theorem ProductNode1377Value : ProductNode1377 = (word 1449623135 1466361356 280825075 47424324 0 0 0 0) := by
  unfold ProductNode1377
  rw [ProductNode1326Value,ProductNode1376Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2137064384 2139239072 1579127914 1045366116 0 0 0 0 909631747 2124272200 490388443 1979913395 0 0 0 0 1449623135 1466361356 280825075 47424324 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1377Value
def ProductNode1378 : WideExact := (word 1715299288 0 0 0 0 0 0 0) ^ 0
theorem ProductNode1378Value : ProductNode1378 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1378
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1378Value
def ProductNode1379 : WideExact := (word 1715299288 0 0 0 0 0 0 0) ^ 1
theorem ProductNode1379Value : ProductNode1379 = (word 1715299288 0 0 0 0 0 0 0) := by
  unfold ProductNode1379
  have hp := ProductNode1378Value
  change ((word 1715299288 0 0 0 0 0 0 0)) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 1715299288 0 0 0 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  exact product_power (word 1715299288 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1715299288 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1715299288 0 0 0 0 0 0 0 1715299288 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1379Value
def ProductNode1380 : WideExact := (word 1715299288 0 0 0 0 0 0 0) ^ 2
theorem ProductNode1380Value : ProductNode1380 = (word 764066514 0 0 0 0 0 0 0) := by
  unfold ProductNode1380
  have hp := ProductNode1379Value
  change ((word 1715299288 0 0 0 0 0 0 0)) ^ 1 = (word 1715299288 0 0 0 0 0 0 0) at hp
  change (word 1715299288 0 0 0 0 0 0 0) ^ 1 = (word 1715299288 0 0 0 0 0 0 0) at hp
  exact product_power (word 1715299288 0 0 0 0 0 0 0) (word 1715299288 0 0 0 0 0 0 0) (word 764066514 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1715299288 0 0 0 0 0 0 0 1715299288 0 0 0 0 0 0 0 764066514 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1380Value
def ProductNode1381 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1380
theorem ProductNode1381Value : ProductNode1381 = (word 1528133028 0 0 0 0 0 0 0) := by
  unfold ProductNode1381
  rw [ProductNode1380Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 764066514 0 0 0 0 0 0 0 1528133028 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1381Value
def ProductNode1382 : WideExact := ProductNode1381 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1382Value : ProductNode1382 = (word 1528133027 0 0 0 0 0 0 0) := by
  unfold ProductNode1382
  rw [ProductNode1381Value]
  exact product_sub (word 1528133028 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1528133027 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1528133027 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1528133028 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1382Value
def ProductNode1383 : WideExact := ProductNode1382 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1383Value : ProductNode1383 = (word 1528133026 0 0 0 0 0 0 0) := by
  unfold ProductNode1383
  rw [ProductNode1382Value]
  exact product_sub (word 1528133027 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1528133026 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1528133026 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1528133027 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1383Value
def ProductNode1384 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode1383
theorem ProductNode1384Value : ProductNode1384 = (word 1706251405 236716461 444580265 1789945784 0 0 0 0) := by
  unfold ProductNode1384
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode1383Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 1528133026 0 0 0 0 0 0 0 1706251405 236716461 444580265 1789945784 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1384Value
def ProductNode1385 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1384
theorem ProductNode1385Value : ProductNode1385 = (word 1706251406 236716461 444580265 1789945784 0 0 0 0) := by
  unfold ProductNode1385
  rw [ProductNode1384Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1706251405 236716461 444580265 1789945784 0 0 0 0 1706251406 236716461 444580265 1789945784 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1385Value
def ProductNode1386 : WideExact := ProductNode1382 ^ 0
theorem ProductNode1386Value : ProductNode1386 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1386
  rw [ProductNode1382Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1386Value
def ProductNode1387 : WideExact := ProductNode1382 ^ 1
theorem ProductNode1387Value : ProductNode1387 = (word 1528133027 0 0 0 0 0 0 0) := by
  unfold ProductNode1387
  have hp := ProductNode1386Value
  change (ProductNode1382) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1382Value] at hp
  rw [ProductNode1382Value]
  exact product_power (word 1528133027 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1528133027 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1528133027 0 0 0 0 0 0 0 1528133027 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1387Value
def ProductNode1388 : WideExact := ProductNode1382 ^ 2
theorem ProductNode1388Value : ProductNode1388 = (word 631041190 0 0 0 0 0 0 0) := by
  unfold ProductNode1388
  have hp := ProductNode1387Value
  change (ProductNode1382) ^ 1 = (word 1528133027 0 0 0 0 0 0 0) at hp
  rw [ProductNode1382Value] at hp
  rw [ProductNode1382Value]
  exact product_power (word 1528133027 0 0 0 0 0 0 0) (word 1528133027 0 0 0 0 0 0 0) (word 631041190 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1528133027 0 0 0 0 0 0 0 1528133027 0 0 0 0 0 0 0 631041190 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1388Value
def ProductNode1389 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1388
theorem ProductNode1389Value : ProductNode1389 = (word 1262082380 0 0 0 0 0 0 0) := by
  unfold ProductNode1389
  rw [ProductNode1388Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 631041190 0 0 0 0 0 0 0 1262082380 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1389Value
def ProductNode1390 : WideExact := ProductNode1389 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1390Value : ProductNode1390 = (word 1262082379 0 0 0 0 0 0 0) := by
  unfold ProductNode1390
  rw [ProductNode1389Value]
  exact product_sub (word 1262082380 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1262082379 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1262082379 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1262082380 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1390Value
def ProductNode1391 : WideExact := ProductNode1390 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1391Value : ProductNode1391 = (word 1262082378 0 0 0 0 0 0 0) := by
  unfold ProductNode1391
  rw [ProductNode1390Value]
  exact product_sub (word 1262082379 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1262082378 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1262082378 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1262082379 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1391Value
def ProductNode1392 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode1391
theorem ProductNode1392Value : ProductNode1392 = (word 1201877735 700952555 348600726 22872044 0 0 0 0) := by
  unfold ProductNode1392
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode1391Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 1262082378 0 0 0 0 0 0 0 1201877735 700952555 348600726 22872044 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1392Value
def ProductNode1393 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1392
theorem ProductNode1393Value : ProductNode1393 = (word 1201877736 700952555 348600726 22872044 0 0 0 0) := by
  unfold ProductNode1393
  rw [ProductNode1392Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1201877735 700952555 348600726 22872044 0 0 0 0 1201877736 700952555 348600726 22872044 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1393Value
def ProductNode1394 : WideExact := ProductNode1390 ^ 0
theorem ProductNode1394Value : ProductNode1394 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1394
  rw [ProductNode1390Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1394Value
def ProductNode1395 : WideExact := ProductNode1390 ^ 1
theorem ProductNode1395Value : ProductNode1395 = (word 1262082379 0 0 0 0 0 0 0) := by
  unfold ProductNode1395
  have hp := ProductNode1394Value
  change (ProductNode1390) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1390Value] at hp
  rw [ProductNode1390Value]
  exact product_power (word 1262082379 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1262082379 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1262082379 0 0 0 0 0 0 0 1262082379 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1395Value
def ProductNode1396 : WideExact := ProductNode1390 ^ 2
theorem ProductNode1396Value : ProductNode1396 = (word 437002434 0 0 0 0 0 0 0) := by
  unfold ProductNode1396
  have hp := ProductNode1395Value
  change (ProductNode1390) ^ 1 = (word 1262082379 0 0 0 0 0 0 0) at hp
  rw [ProductNode1390Value] at hp
  rw [ProductNode1390Value]
  exact product_power (word 1262082379 0 0 0 0 0 0 0) (word 1262082379 0 0 0 0 0 0 0) (word 437002434 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1262082379 0 0 0 0 0 0 0 1262082379 0 0 0 0 0 0 0 437002434 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1396Value
def ProductNode1397 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1396
theorem ProductNode1397Value : ProductNode1397 = (word 874004868 0 0 0 0 0 0 0) := by
  unfold ProductNode1397
  rw [ProductNode1396Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 437002434 0 0 0 0 0 0 0 874004868 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1397Value
def ProductNode1398 : WideExact := ProductNode1397 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1398Value : ProductNode1398 = (word 874004867 0 0 0 0 0 0 0) := by
  unfold ProductNode1398
  rw [ProductNode1397Value]
  exact product_sub (word 874004868 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 874004867 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 874004867 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 874004868 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1398Value
def ProductNode1399 : WideExact := ProductNode1398 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1399Value : ProductNode1399 = (word 874004866 0 0 0 0 0 0 0) := by
  unfold ProductNode1399
  rw [ProductNode1398Value]
  exact product_sub (word 874004867 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 874004866 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 874004866 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 874004867 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1399Value
def ProductNode1400 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode1399
theorem ProductNode1400Value : ProductNode1400 = (word 243073446 1886779940 2111128282 1137093179 0 0 0 0) := by
  unfold ProductNode1400
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode1399Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 874004866 0 0 0 0 0 0 0 243073446 1886779940 2111128282 1137093179 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1400Value
def ProductNode1401 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1400
theorem ProductNode1401Value : ProductNode1401 = (word 243073447 1886779940 2111128282 1137093179 0 0 0 0) := by
  unfold ProductNode1401
  rw [ProductNode1400Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 243073446 1886779940 2111128282 1137093179 0 0 0 0 243073447 1886779940 2111128282 1137093179 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1401Value
def ProductNode1402 : WideExact := ProductNode1398 ^ 0
theorem ProductNode1402Value : ProductNode1402 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1402
  rw [ProductNode1398Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1402Value
def ProductNode1403 : WideExact := ProductNode1398 ^ 1
theorem ProductNode1403Value : ProductNode1403 = (word 874004867 0 0 0 0 0 0 0) := by
  unfold ProductNode1403
  have hp := ProductNode1402Value
  change (ProductNode1398) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1398Value] at hp
  rw [ProductNode1398Value]
  exact product_power (word 874004867 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 874004867 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 874004867 0 0 0 0 0 0 0 874004867 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1403Value
def ProductNode1404 : WideExact := ProductNode1398 ^ 2
theorem ProductNode1404Value : ProductNode1404 = (word 646415068 0 0 0 0 0 0 0) := by
  unfold ProductNode1404
  have hp := ProductNode1403Value
  change (ProductNode1398) ^ 1 = (word 874004867 0 0 0 0 0 0 0) at hp
  rw [ProductNode1398Value] at hp
  rw [ProductNode1398Value]
  exact product_power (word 874004867 0 0 0 0 0 0 0) (word 874004867 0 0 0 0 0 0 0) (word 646415068 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 874004867 0 0 0 0 0 0 0 874004867 0 0 0 0 0 0 0 646415068 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1404Value
def ProductNode1405 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1404
theorem ProductNode1405Value : ProductNode1405 = (word 1292830136 0 0 0 0 0 0 0) := by
  unfold ProductNode1405
  rw [ProductNode1404Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 646415068 0 0 0 0 0 0 0 1292830136 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1405Value
def ProductNode1406 : WideExact := ProductNode1405 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1406Value : ProductNode1406 = (word 1292830135 0 0 0 0 0 0 0) := by
  unfold ProductNode1406
  rw [ProductNode1405Value]
  exact product_sub (word 1292830136 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1292830135 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1292830135 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1292830136 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1406Value
def ProductNode1407 : WideExact := ProductNode1406 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1407Value : ProductNode1407 = (word 1292830134 0 0 0 0 0 0 0) := by
  unfold ProductNode1407
  rw [ProductNode1406Value]
  exact product_sub (word 1292830135 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1292830134 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1292830134 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1292830135 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1407Value
def ProductNode1408 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode1407
theorem ProductNode1408Value : ProductNode1408 = (word 1161406653 1886415495 337355998 2068437967 0 0 0 0) := by
  unfold ProductNode1408
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode1407Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 1292830134 0 0 0 0 0 0 0 1161406653 1886415495 337355998 2068437967 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1408Value
def ProductNode1409 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1408
theorem ProductNode1409Value : ProductNode1409 = (word 1161406654 1886415495 337355998 2068437967 0 0 0 0) := by
  unfold ProductNode1409
  rw [ProductNode1408Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1161406653 1886415495 337355998 2068437967 0 0 0 0 1161406654 1886415495 337355998 2068437967 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1409Value
def ProductNode1410 : WideExact := ProductNode1406 ^ 0
theorem ProductNode1410Value : ProductNode1410 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1410
  rw [ProductNode1406Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1410Value
def ProductNode1411 : WideExact := ProductNode1406 ^ 1
theorem ProductNode1411Value : ProductNode1411 = (word 1292830135 0 0 0 0 0 0 0) := by
  unfold ProductNode1411
  have hp := ProductNode1410Value
  change (ProductNode1406) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1406Value] at hp
  rw [ProductNode1406Value]
  exact product_power (word 1292830135 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1292830135 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1292830135 0 0 0 0 0 0 0 1292830135 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1411Value
def ProductNode1412 : WideExact := ProductNode1406 ^ 2
theorem ProductNode1412Value : ProductNode1412 = (word 1878441332 0 0 0 0 0 0 0) := by
  unfold ProductNode1412
  have hp := ProductNode1411Value
  change (ProductNode1406) ^ 1 = (word 1292830135 0 0 0 0 0 0 0) at hp
  rw [ProductNode1406Value] at hp
  rw [ProductNode1406Value]
  exact product_power (word 1292830135 0 0 0 0 0 0 0) (word 1292830135 0 0 0 0 0 0 0) (word 1878441332 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1292830135 0 0 0 0 0 0 0 1292830135 0 0 0 0 0 0 0 1878441332 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1412Value
def ProductNode1413 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1412
theorem ProductNode1413Value : ProductNode1413 = (word 1609399017 0 0 0 0 0 0 0) := by
  unfold ProductNode1413
  rw [ProductNode1412Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1878441332 0 0 0 0 0 0 0 1609399017 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1413Value
def ProductNode1414 : WideExact := ProductNode1413 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1414Value : ProductNode1414 = (word 1609399016 0 0 0 0 0 0 0) := by
  unfold ProductNode1414
  rw [ProductNode1413Value]
  exact product_sub (word 1609399017 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1609399016 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1609399016 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1609399017 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1414Value
def ProductNode1415 : WideExact := ProductNode1414 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1415Value : ProductNode1415 = (word 1609399015 0 0 0 0 0 0 0) := by
  unfold ProductNode1415
  rw [ProductNode1414Value]
  exact product_sub (word 1609399016 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1609399015 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1609399015 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1609399016 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1415Value
def ProductNode1416 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode1415
theorem ProductNode1416Value : ProductNode1416 = (word 27062591 2119137926 1418109990 1867463981 0 0 0 0) := by
  unfold ProductNode1416
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode1415Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 1609399015 0 0 0 0 0 0 0 27062591 2119137926 1418109990 1867463981 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1416Value
def ProductNode1417 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1416
theorem ProductNode1417Value : ProductNode1417 = (word 27062592 2119137926 1418109990 1867463981 0 0 0 0) := by
  unfold ProductNode1417
  rw [ProductNode1416Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 27062591 2119137926 1418109990 1867463981 0 0 0 0 27062592 2119137926 1418109990 1867463981 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1417Value
def ProductNode1418 : WideExact := ProductNode1414 ^ 0
theorem ProductNode1418Value : ProductNode1418 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1418
  rw [ProductNode1414Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1418Value
def ProductNode1419 : WideExact := ProductNode1414 ^ 1
theorem ProductNode1419Value : ProductNode1419 = (word 1609399016 0 0 0 0 0 0 0) := by
  unfold ProductNode1419
  have hp := ProductNode1418Value
  change (ProductNode1414) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1414Value] at hp
  rw [ProductNode1414Value]
  exact product_power (word 1609399016 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1609399016 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1609399016 0 0 0 0 0 0 0 1609399016 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1419Value
def ProductNode1420 : WideExact := ProductNode1414 ^ 2
theorem ProductNode1420Value : ProductNode1420 = (word 1148595530 0 0 0 0 0 0 0) := by
  unfold ProductNode1420
  have hp := ProductNode1419Value
  change (ProductNode1414) ^ 1 = (word 1609399016 0 0 0 0 0 0 0) at hp
  rw [ProductNode1414Value] at hp
  rw [ProductNode1414Value]
  exact product_power (word 1609399016 0 0 0 0 0 0 0) (word 1609399016 0 0 0 0 0 0 0) (word 1148595530 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1609399016 0 0 0 0 0 0 0 1609399016 0 0 0 0 0 0 0 1148595530 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1420Value
def ProductNode1421 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1420
theorem ProductNode1421Value : ProductNode1421 = (word 149707413 0 0 0 0 0 0 0) := by
  unfold ProductNode1421
  rw [ProductNode1420Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1148595530 0 0 0 0 0 0 0 149707413 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1421Value
def ProductNode1422 : WideExact := ProductNode1421 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1422Value : ProductNode1422 = (word 149707412 0 0 0 0 0 0 0) := by
  unfold ProductNode1422
  rw [ProductNode1421Value]
  exact product_sub (word 149707413 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 149707412 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 149707412 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 149707413 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1422Value
def ProductNode1423 : WideExact := ProductNode1422 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1423Value : ProductNode1423 = (word 149707411 0 0 0 0 0 0 0) := by
  unfold ProductNode1423
  rw [ProductNode1422Value]
  exact product_sub (word 149707412 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 149707411 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 149707411 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 149707412 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1423Value
def ProductNode1424 : WideExact := (LiteralOpeningView.eK Final05Point) * ProductNode1423
theorem ProductNode1424Value : ProductNode1424 = (word 1927557630 539729152 1853575945 1198433623 0 0 0 0) := by
  unfold ProductNode1424
  rw [show (LiteralOpeningView.eK Final05Point) = (word 639854340 1505613629 721457992 715650501 0 0 0 0) from rfl]
  rw [ProductNode1423Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 149707411 0 0 0 0 0 0 0 1927557630 539729152 1853575945 1198433623 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1424Value
end AspisRefine.PinnedArithmetic
