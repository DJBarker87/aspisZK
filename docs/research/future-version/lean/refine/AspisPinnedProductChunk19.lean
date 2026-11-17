import AspisPinnedProductChunk18
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1
def ProductNode1425 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1424
theorem ProductNode1425Value : ProductNode1425 = (word 1927557631 539729152 1853575945 1198433623 0 0 0 0) := by
  unfold ProductNode1425
  rw [ProductNode1424Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1927557630 539729152 1853575945 1198433623 0 0 0 0 1927557631 539729152 1853575945 1198433623 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1425Value
def ProductNode1426 : WideExact := ProductNode1422 ^ 0
theorem ProductNode1426Value : ProductNode1426 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1426
  rw [ProductNode1422Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1426Value
def ProductNode1427 : WideExact := ProductNode1422 ^ 1
theorem ProductNode1427Value : ProductNode1427 = (word 149707412 0 0 0 0 0 0 0) := by
  unfold ProductNode1427
  have hp := ProductNode1426Value
  change (ProductNode1422) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1422Value] at hp
  rw [ProductNode1422Value]
  exact product_power (word 149707412 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 149707412 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 149707412 0 0 0 0 0 0 0 149707412 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1427Value
def ProductNode1428 : WideExact := ProductNode1422 ^ 2
theorem ProductNode1428Value : ProductNode1428 = (word 1636541776 0 0 0 0 0 0 0) := by
  unfold ProductNode1428
  have hp := ProductNode1427Value
  change (ProductNode1422) ^ 1 = (word 149707412 0 0 0 0 0 0 0) at hp
  rw [ProductNode1422Value] at hp
  rw [ProductNode1422Value]
  exact product_power (word 149707412 0 0 0 0 0 0 0) (word 149707412 0 0 0 0 0 0 0) (word 1636541776 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 149707412 0 0 0 0 0 0 0 149707412 0 0 0 0 0 0 0 1636541776 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1428Value
def ProductNode1429 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1428
theorem ProductNode1429Value : ProductNode1429 = (word 1125599905 0 0 0 0 0 0 0) := by
  unfold ProductNode1429
  rw [ProductNode1428Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1636541776 0 0 0 0 0 0 0 1125599905 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1429Value
def ProductNode1430 : WideExact := ProductNode1429 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1430Value : ProductNode1430 = (word 1125599904 0 0 0 0 0 0 0) := by
  unfold ProductNode1430
  rw [ProductNode1429Value]
  exact product_sub (word 1125599905 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1125599904 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1125599904 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1125599905 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1430Value
def ProductNode1431 : WideExact := ProductNode1425 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode1431Value : ProductNode1431 = (word 1927557631 539729152 1853575945 1198433623 0 0 0 0) := by
  unfold ProductNode1431
  rw [ProductNode1425Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode1431Value
def ProductNode1432 : WideExact := ProductNode1417 * ProductNode1431
theorem ProductNode1432Value : ProductNode1432 = (word 1038520114 764161733 1694920427 571720633 0 0 0 0) := by
  unfold ProductNode1432
  rw [ProductNode1417Value,ProductNode1431Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 27062592 2119137926 1418109990 1867463981 0 0 0 0 1927557631 539729152 1853575945 1198433623 0 0 0 0 1038520114 764161733 1694920427 571720633 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1432Value
def ProductNode1433 : WideExact := ProductNode1409 * ProductNode1432
theorem ProductNode1433Value : ProductNode1433 = (word 201538469 826248864 561233786 1860184173 0 0 0 0) := by
  unfold ProductNode1433
  rw [ProductNode1409Value,ProductNode1432Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1161406654 1886415495 337355998 2068437967 0 0 0 0 1038520114 764161733 1694920427 571720633 0 0 0 0 201538469 826248864 561233786 1860184173 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1433Value
def ProductNode1434 : WideExact := ProductNode1401 * ProductNode1433
theorem ProductNode1434Value : ProductNode1434 = (word 1348326577 1509681967 1600843209 1096171770 0 0 0 0) := by
  unfold ProductNode1434
  rw [ProductNode1401Value,ProductNode1433Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 243073447 1886779940 2111128282 1137093179 0 0 0 0 201538469 826248864 561233786 1860184173 0 0 0 0 1348326577 1509681967 1600843209 1096171770 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1434Value
def ProductNode1435 : WideExact := ProductNode1393 * ProductNode1434
theorem ProductNode1435Value : ProductNode1435 = (word 2026747672 1487973094 1041722573 1269094366 0 0 0 0) := by
  unfold ProductNode1435
  rw [ProductNode1393Value,ProductNode1434Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1201877736 700952555 348600726 22872044 0 0 0 0 1348326577 1509681967 1600843209 1096171770 0 0 0 0 2026747672 1487973094 1041722573 1269094366 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1435Value
def ProductNode1436 : WideExact := ProductNode1385 * ProductNode1435
theorem ProductNode1436Value : ProductNode1436 = (word 190717858 1868861947 393817842 1086575868 0 0 0 0) := by
  unfold ProductNode1436
  rw [ProductNode1385Value,ProductNode1435Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1706251406 236716461 444580265 1789945784 0 0 0 0 2026747672 1487973094 1041722573 1269094366 0 0 0 0 190717858 1868861947 393817842 1086575868 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1436Value
def ProductNode1437 : WideExact := (word 1816126438 0 0 0 0 0 0 0) ^ 0
theorem ProductNode1437Value : ProductNode1437 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1437
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1437Value
def ProductNode1438 : WideExact := (word 1816126438 0 0 0 0 0 0 0) ^ 1
theorem ProductNode1438Value : ProductNode1438 = (word 1816126438 0 0 0 0 0 0 0) := by
  unfold ProductNode1438
  have hp := ProductNode1437Value
  change ((word 1816126438 0 0 0 0 0 0 0)) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 1816126438 0 0 0 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  exact product_power (word 1816126438 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1816126438 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1816126438 0 0 0 0 0 0 0 1816126438 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1438Value
def ProductNode1439 : WideExact := (word 1816126438 0 0 0 0 0 0 0) ^ 2
theorem ProductNode1439Value : ProductNode1439 = (word 1637983004 0 0 0 0 0 0 0) := by
  unfold ProductNode1439
  have hp := ProductNode1438Value
  change ((word 1816126438 0 0 0 0 0 0 0)) ^ 1 = (word 1816126438 0 0 0 0 0 0 0) at hp
  change (word 1816126438 0 0 0 0 0 0 0) ^ 1 = (word 1816126438 0 0 0 0 0 0 0) at hp
  exact product_power (word 1816126438 0 0 0 0 0 0 0) (word 1816126438 0 0 0 0 0 0 0) (word 1637983004 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1816126438 0 0 0 0 0 0 0 1816126438 0 0 0 0 0 0 0 1637983004 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1439Value
def ProductNode1440 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1439
theorem ProductNode1440Value : ProductNode1440 = (word 1128482361 0 0 0 0 0 0 0) := by
  unfold ProductNode1440
  rw [ProductNode1439Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1637983004 0 0 0 0 0 0 0 1128482361 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1440Value
def ProductNode1441 : WideExact := ProductNode1440 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1441Value : ProductNode1441 = (word 1128482360 0 0 0 0 0 0 0) := by
  unfold ProductNode1441
  rw [ProductNode1440Value]
  exact product_sub (word 1128482361 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1128482360 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1128482360 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1128482361 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1441Value
def ProductNode1442 : WideExact := ProductNode1441 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1442Value : ProductNode1442 = (word 1128482359 0 0 0 0 0 0 0) := by
  unfold ProductNode1442
  rw [ProductNode1441Value]
  exact product_sub (word 1128482360 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1128482359 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1128482359 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1128482360 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1442Value
def ProductNode1443 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode1442
theorem ProductNode1443Value : ProductNode1443 = (word 459129899 1949300817 731165889 746003798 0 0 0 0) := by
  unfold ProductNode1443
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode1442Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 1128482359 0 0 0 0 0 0 0 459129899 1949300817 731165889 746003798 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1443Value
def ProductNode1444 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1443
theorem ProductNode1444Value : ProductNode1444 = (word 459129900 1949300817 731165889 746003798 0 0 0 0) := by
  unfold ProductNode1444
  rw [ProductNode1443Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 459129899 1949300817 731165889 746003798 0 0 0 0 459129900 1949300817 731165889 746003798 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1444Value
def ProductNode1445 : WideExact := ProductNode1441 ^ 0
theorem ProductNode1445Value : ProductNode1445 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1445
  rw [ProductNode1441Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1445Value
def ProductNode1446 : WideExact := ProductNode1441 ^ 1
theorem ProductNode1446Value : ProductNode1446 = (word 1128482360 0 0 0 0 0 0 0) := by
  unfold ProductNode1446
  have hp := ProductNode1445Value
  change (ProductNode1441) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1441Value] at hp
  rw [ProductNode1441Value]
  exact product_power (word 1128482360 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1128482360 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1128482360 0 0 0 0 0 0 0 1128482360 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1446Value
def ProductNode1447 : WideExact := ProductNode1441 ^ 2
theorem ProductNode1447Value : ProductNode1447 = (word 1206598942 0 0 0 0 0 0 0) := by
  unfold ProductNode1447
  have hp := ProductNode1446Value
  change (ProductNode1441) ^ 1 = (word 1128482360 0 0 0 0 0 0 0) at hp
  rw [ProductNode1441Value] at hp
  rw [ProductNode1441Value]
  exact product_power (word 1128482360 0 0 0 0 0 0 0) (word 1128482360 0 0 0 0 0 0 0) (word 1206598942 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1128482360 0 0 0 0 0 0 0 1128482360 0 0 0 0 0 0 0 1206598942 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1447Value
def ProductNode1448 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1447
theorem ProductNode1448Value : ProductNode1448 = (word 265714237 0 0 0 0 0 0 0) := by
  unfold ProductNode1448
  rw [ProductNode1447Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1206598942 0 0 0 0 0 0 0 265714237 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1448Value
def ProductNode1449 : WideExact := ProductNode1448 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1449Value : ProductNode1449 = (word 265714236 0 0 0 0 0 0 0) := by
  unfold ProductNode1449
  rw [ProductNode1448Value]
  exact product_sub (word 265714237 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 265714236 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 265714236 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 265714237 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1449Value
def ProductNode1450 : WideExact := ProductNode1449 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1450Value : ProductNode1450 = (word 265714235 0 0 0 0 0 0 0) := by
  unfold ProductNode1450
  rw [ProductNode1449Value]
  exact product_sub (word 265714236 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 265714235 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 265714235 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 265714236 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1450Value
def ProductNode1451 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode1450
theorem ProductNode1451Value : ProductNode1451 = (word 352040366 858275683 1000916620 1791788466 0 0 0 0) := by
  unfold ProductNode1451
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode1450Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 265714235 0 0 0 0 0 0 0 352040366 858275683 1000916620 1791788466 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1451Value
def ProductNode1452 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1451
theorem ProductNode1452Value : ProductNode1452 = (word 352040367 858275683 1000916620 1791788466 0 0 0 0) := by
  unfold ProductNode1452
  rw [ProductNode1451Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 352040366 858275683 1000916620 1791788466 0 0 0 0 352040367 858275683 1000916620 1791788466 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1452Value
def ProductNode1453 : WideExact := ProductNode1449 ^ 0
theorem ProductNode1453Value : ProductNode1453 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1453
  rw [ProductNode1449Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1453Value
def ProductNode1454 : WideExact := ProductNode1449 ^ 1
theorem ProductNode1454Value : ProductNode1454 = (word 265714236 0 0 0 0 0 0 0) := by
  unfold ProductNode1454
  have hp := ProductNode1453Value
  change (ProductNode1449) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1449Value] at hp
  rw [ProductNode1449Value]
  exact product_power (word 265714236 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 265714236 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 265714236 0 0 0 0 0 0 0 265714236 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1454Value
def ProductNode1455 : WideExact := ProductNode1449 ^ 2
theorem ProductNode1455Value : ProductNode1455 = (word 547547671 0 0 0 0 0 0 0) := by
  unfold ProductNode1455
  have hp := ProductNode1454Value
  change (ProductNode1449) ^ 1 = (word 265714236 0 0 0 0 0 0 0) at hp
  rw [ProductNode1449Value] at hp
  rw [ProductNode1449Value]
  exact product_power (word 265714236 0 0 0 0 0 0 0) (word 265714236 0 0 0 0 0 0 0) (word 547547671 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 265714236 0 0 0 0 0 0 0 265714236 0 0 0 0 0 0 0 547547671 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1455Value
def ProductNode1456 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1455
theorem ProductNode1456Value : ProductNode1456 = (word 1095095342 0 0 0 0 0 0 0) := by
  unfold ProductNode1456
  rw [ProductNode1455Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 547547671 0 0 0 0 0 0 0 1095095342 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1456Value
def ProductNode1457 : WideExact := ProductNode1456 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1457Value : ProductNode1457 = (word 1095095341 0 0 0 0 0 0 0) := by
  unfold ProductNode1457
  rw [ProductNode1456Value]
  exact product_sub (word 1095095342 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1095095341 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1095095341 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1095095342 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1457Value
def ProductNode1458 : WideExact := ProductNode1457 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1458Value : ProductNode1458 = (word 1095095340 0 0 0 0 0 0 0) := by
  unfold ProductNode1458
  rw [ProductNode1457Value]
  exact product_sub (word 1095095341 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1095095340 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1095095340 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1095095341 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1458Value
def ProductNode1459 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode1458
theorem ProductNode1459Value : ProductNode1459 = (word 855831444 168562669 1116706999 1928338039 0 0 0 0) := by
  unfold ProductNode1459
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode1458Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 1095095340 0 0 0 0 0 0 0 855831444 168562669 1116706999 1928338039 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1459Value
def ProductNode1460 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1459
theorem ProductNode1460Value : ProductNode1460 = (word 855831445 168562669 1116706999 1928338039 0 0 0 0) := by
  unfold ProductNode1460
  rw [ProductNode1459Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 855831444 168562669 1116706999 1928338039 0 0 0 0 855831445 168562669 1116706999 1928338039 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1460Value
def ProductNode1461 : WideExact := ProductNode1457 ^ 0
theorem ProductNode1461Value : ProductNode1461 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1461
  rw [ProductNode1457Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1461Value
def ProductNode1462 : WideExact := ProductNode1457 ^ 1
theorem ProductNode1462Value : ProductNode1462 = (word 1095095341 0 0 0 0 0 0 0) := by
  unfold ProductNode1462
  have hp := ProductNode1461Value
  change (ProductNode1457) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1457Value] at hp
  rw [ProductNode1457Value]
  exact product_power (word 1095095341 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1095095341 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1095095341 0 0 0 0 0 0 0 1095095341 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1462Value
def ProductNode1463 : WideExact := ProductNode1457 ^ 2
theorem ProductNode1463Value : ProductNode1463 = (word 191209855 0 0 0 0 0 0 0) := by
  unfold ProductNode1463
  have hp := ProductNode1462Value
  change (ProductNode1457) ^ 1 = (word 1095095341 0 0 0 0 0 0 0) at hp
  rw [ProductNode1457Value] at hp
  rw [ProductNode1457Value]
  exact product_power (word 1095095341 0 0 0 0 0 0 0) (word 1095095341 0 0 0 0 0 0 0) (word 191209855 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1095095341 0 0 0 0 0 0 0 1095095341 0 0 0 0 0 0 0 191209855 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1463Value
def ProductNode1464 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1463
theorem ProductNode1464Value : ProductNode1464 = (word 382419710 0 0 0 0 0 0 0) := by
  unfold ProductNode1464
  rw [ProductNode1463Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 191209855 0 0 0 0 0 0 0 382419710 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1464Value
def ProductNode1465 : WideExact := ProductNode1464 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1465Value : ProductNode1465 = (word 382419709 0 0 0 0 0 0 0) := by
  unfold ProductNode1465
  rw [ProductNode1464Value]
  exact product_sub (word 382419710 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 382419709 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 382419709 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 382419710 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1465Value
def ProductNode1466 : WideExact := ProductNode1465 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1466Value : ProductNode1466 = (word 382419708 0 0 0 0 0 0 0) := by
  unfold ProductNode1466
  rw [ProductNode1465Value]
  exact product_sub (word 382419709 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 382419708 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 382419708 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 382419709 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1466Value
def ProductNode1467 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode1466
theorem ProductNode1467Value : ProductNode1467 = (word 1602527139 1545159330 786947736 805329963 0 0 0 0) := by
  unfold ProductNode1467
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode1466Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 382419708 0 0 0 0 0 0 0 1602527139 1545159330 786947736 805329963 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1467Value
def ProductNode1468 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1467
theorem ProductNode1468Value : ProductNode1468 = (word 1602527140 1545159330 786947736 805329963 0 0 0 0) := by
  unfold ProductNode1468
  rw [ProductNode1467Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1602527139 1545159330 786947736 805329963 0 0 0 0 1602527140 1545159330 786947736 805329963 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1468Value
def ProductNode1469 : WideExact := ProductNode1465 ^ 0
theorem ProductNode1469Value : ProductNode1469 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1469
  rw [ProductNode1465Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1469Value
def ProductNode1470 : WideExact := ProductNode1465 ^ 1
theorem ProductNode1470Value : ProductNode1470 = (word 382419709 0 0 0 0 0 0 0) := by
  unfold ProductNode1470
  have hp := ProductNode1469Value
  change (ProductNode1465) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1465Value] at hp
  rw [ProductNode1465Value]
  exact product_power (word 382419709 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 382419709 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 382419709 0 0 0 0 0 0 0 382419709 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1470Value
def ProductNode1471 : WideExact := ProductNode1465 ^ 2
theorem ProductNode1471Value : ProductNode1471 = (word 1322553302 0 0 0 0 0 0 0) := by
  unfold ProductNode1471
  have hp := ProductNode1470Value
  change (ProductNode1465) ^ 1 = (word 382419709 0 0 0 0 0 0 0) at hp
  rw [ProductNode1465Value] at hp
  rw [ProductNode1465Value]
  exact product_power (word 382419709 0 0 0 0 0 0 0) (word 382419709 0 0 0 0 0 0 0) (word 1322553302 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 382419709 0 0 0 0 0 0 0 382419709 0 0 0 0 0 0 0 1322553302 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1471Value
def ProductNode1472 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1471
theorem ProductNode1472Value : ProductNode1472 = (word 497622957 0 0 0 0 0 0 0) := by
  unfold ProductNode1472
  rw [ProductNode1471Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1322553302 0 0 0 0 0 0 0 497622957 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1472Value
def ProductNode1473 : WideExact := ProductNode1472 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1473Value : ProductNode1473 = (word 497622956 0 0 0 0 0 0 0) := by
  unfold ProductNode1473
  rw [ProductNode1472Value]
  exact product_sub (word 497622957 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 497622956 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 497622956 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 497622957 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1473Value
def ProductNode1474 : WideExact := ProductNode1473 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1474Value : ProductNode1474 = (word 497622955 0 0 0 0 0 0 0) := by
  unfold ProductNode1474
  rw [ProductNode1473Value]
  exact product_sub (word 497622956 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 497622955 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 497622955 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 497622956 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1474Value
def ProductNode1475 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode1474
theorem ProductNode1475Value : ProductNode1475 = (word 832296666 197682420 1357512722 283132314 0 0 0 0) := by
  unfold ProductNode1475
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode1474Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 497622955 0 0 0 0 0 0 0 832296666 197682420 1357512722 283132314 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1475Value
def ProductNode1476 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1475
theorem ProductNode1476Value : ProductNode1476 = (word 832296667 197682420 1357512722 283132314 0 0 0 0) := by
  unfold ProductNode1476
  rw [ProductNode1475Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 832296666 197682420 1357512722 283132314 0 0 0 0 832296667 197682420 1357512722 283132314 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1476Value
def ProductNode1477 : WideExact := ProductNode1473 ^ 0
theorem ProductNode1477Value : ProductNode1477 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1477
  rw [ProductNode1473Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1477Value
def ProductNode1478 : WideExact := ProductNode1473 ^ 1
theorem ProductNode1478Value : ProductNode1478 = (word 497622956 0 0 0 0 0 0 0) := by
  unfold ProductNode1478
  have hp := ProductNode1477Value
  change (ProductNode1473) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1473Value] at hp
  rw [ProductNode1473Value]
  exact product_power (word 497622956 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 497622956 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 497622956 0 0 0 0 0 0 0 497622956 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1478Value
def ProductNode1479 : WideExact := ProductNode1473 ^ 2
theorem ProductNode1479Value : ProductNode1479 = (word 1407360351 0 0 0 0 0 0 0) := by
  unfold ProductNode1479
  have hp := ProductNode1478Value
  change (ProductNode1473) ^ 1 = (word 497622956 0 0 0 0 0 0 0) at hp
  rw [ProductNode1473Value] at hp
  rw [ProductNode1473Value]
  exact product_power (word 497622956 0 0 0 0 0 0 0) (word 497622956 0 0 0 0 0 0 0) (word 1407360351 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 497622956 0 0 0 0 0 0 0 497622956 0 0 0 0 0 0 0 1407360351 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1479Value
def ProductNode1480 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1479
theorem ProductNode1480Value : ProductNode1480 = (word 667237055 0 0 0 0 0 0 0) := by
  unfold ProductNode1480
  rw [ProductNode1479Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1407360351 0 0 0 0 0 0 0 667237055 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1480Value
def ProductNode1481 : WideExact := ProductNode1480 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1481Value : ProductNode1481 = (word 667237054 0 0 0 0 0 0 0) := by
  unfold ProductNode1481
  rw [ProductNode1480Value]
  exact product_sub (word 667237055 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 667237054 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 667237054 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 667237055 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1481Value
def ProductNode1482 : WideExact := ProductNode1481 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1482Value : ProductNode1482 = (word 667237053 0 0 0 0 0 0 0) := by
  unfold ProductNode1482
  rw [ProductNode1481Value]
  exact product_sub (word 667237054 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 667237053 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 667237053 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 667237054 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1482Value
def ProductNode1483 : WideExact := (LiteralOpeningView.eK Final05Point) * ProductNode1482
theorem ProductNode1483Value : ProductNode1483 = (word 459768660 1287575801 1016036262 1015610214 0 0 0 0) := by
  unfold ProductNode1483
  rw [show (LiteralOpeningView.eK Final05Point) = (word 639854340 1505613629 721457992 715650501 0 0 0 0) from rfl]
  rw [ProductNode1482Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 667237053 0 0 0 0 0 0 0 459768660 1287575801 1016036262 1015610214 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1483Value
def ProductNode1484 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1483
theorem ProductNode1484Value : ProductNode1484 = (word 459768661 1287575801 1016036262 1015610214 0 0 0 0) := by
  unfold ProductNode1484
  rw [ProductNode1483Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 459768660 1287575801 1016036262 1015610214 0 0 0 0 459768661 1287575801 1016036262 1015610214 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1484Value
def ProductNode1485 : WideExact := ProductNode1481 ^ 0
theorem ProductNode1485Value : ProductNode1485 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1485
  rw [ProductNode1481Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1485Value
def ProductNode1486 : WideExact := ProductNode1481 ^ 1
theorem ProductNode1486Value : ProductNode1486 = (word 667237054 0 0 0 0 0 0 0) := by
  unfold ProductNode1486
  have hp := ProductNode1485Value
  change (ProductNode1481) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1481Value] at hp
  rw [ProductNode1481Value]
  exact product_power (word 667237054 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 667237054 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 667237054 0 0 0 0 0 0 0 667237054 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1486Value
def ProductNode1487 : WideExact := ProductNode1481 ^ 2
theorem ProductNode1487Value : ProductNode1487 = (word 1715602614 0 0 0 0 0 0 0) := by
  unfold ProductNode1487
  have hp := ProductNode1486Value
  change (ProductNode1481) ^ 1 = (word 667237054 0 0 0 0 0 0 0) at hp
  rw [ProductNode1481Value] at hp
  rw [ProductNode1481Value]
  exact product_power (word 667237054 0 0 0 0 0 0 0) (word 667237054 0 0 0 0 0 0 0) (word 1715602614 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 667237054 0 0 0 0 0 0 0 667237054 0 0 0 0 0 0 0 1715602614 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1487Value
def ProductNode1488 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1487
theorem ProductNode1488Value : ProductNode1488 = (word 1283721581 0 0 0 0 0 0 0) := by
  unfold ProductNode1488
  rw [ProductNode1487Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1715602614 0 0 0 0 0 0 0 1283721581 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1488Value
def ProductNode1489 : WideExact := ProductNode1488 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1489Value : ProductNode1489 = (word 1283721580 0 0 0 0 0 0 0) := by
  unfold ProductNode1489
  rw [ProductNode1488Value]
  exact product_sub (word 1283721581 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1283721580 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1283721580 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1283721581 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1489Value
def ProductNode1490 : WideExact := ProductNode1484 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode1490Value : ProductNode1490 = (word 459768661 1287575801 1016036262 1015610214 0 0 0 0) := by
  unfold ProductNode1490
  rw [ProductNode1484Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode1490Value
def ProductNode1491 : WideExact := ProductNode1476 * ProductNode1490
theorem ProductNode1491Value : ProductNode1491 = (word 1247792118 1960067536 2105027385 1644408468 0 0 0 0) := by
  unfold ProductNode1491
  rw [ProductNode1476Value,ProductNode1490Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 832296667 197682420 1357512722 283132314 0 0 0 0 459768661 1287575801 1016036262 1015610214 0 0 0 0 1247792118 1960067536 2105027385 1644408468 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1491Value
def ProductNode1492 : WideExact := ProductNode1468 * ProductNode1491
theorem ProductNode1492Value : ProductNode1492 = (word 1177451404 1942514586 1483113463 1093100566 0 0 0 0) := by
  unfold ProductNode1492
  rw [ProductNode1468Value,ProductNode1491Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1602527140 1545159330 786947736 805329963 0 0 0 0 1247792118 1960067536 2105027385 1644408468 0 0 0 0 1177451404 1942514586 1483113463 1093100566 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1492Value
def ProductNode1493 : WideExact := ProductNode1460 * ProductNode1492
theorem ProductNode1493Value : ProductNode1493 = (word 829233082 854868243 1802881146 1527355716 0 0 0 0) := by
  unfold ProductNode1493
  rw [ProductNode1460Value,ProductNode1492Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 855831445 168562669 1116706999 1928338039 0 0 0 0 1177451404 1942514586 1483113463 1093100566 0 0 0 0 829233082 854868243 1802881146 1527355716 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1493Value
def ProductNode1494 : WideExact := ProductNode1452 * ProductNode1493
theorem ProductNode1494Value : ProductNode1494 = (word 2039757891 1434956318 1759382956 372122888 0 0 0 0) := by
  unfold ProductNode1494
  rw [ProductNode1452Value,ProductNode1493Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 352040367 858275683 1000916620 1791788466 0 0 0 0 829233082 854868243 1802881146 1527355716 0 0 0 0 2039757891 1434956318 1759382956 372122888 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1494Value
def ProductNode1495 : WideExact := ProductNode1444 * ProductNode1494
theorem ProductNode1495Value : ProductNode1495 = (word 417292261 317468011 2035037750 1798715271 0 0 0 0) := by
  unfold ProductNode1495
  rw [ProductNode1444Value,ProductNode1494Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 459129900 1949300817 731165889 746003798 0 0 0 0 2039757891 1434956318 1759382956 372122888 0 0 0 0 417292261 317468011 2035037750 1798715271 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1495Value
def ProductNode1496 : WideExact := (word 922062500 0 0 0 0 0 0 0) ^ 0
theorem ProductNode1496Value : ProductNode1496 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1496
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1496Value
def ProductNode1497 : WideExact := (word 922062500 0 0 0 0 0 0 0) ^ 1
theorem ProductNode1497Value : ProductNode1497 = (word 922062500 0 0 0 0 0 0 0) := by
  unfold ProductNode1497
  have hp := ProductNode1496Value
  change ((word 922062500 0 0 0 0 0 0 0)) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 922062500 0 0 0 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  exact product_power (word 922062500 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 922062500 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 922062500 0 0 0 0 0 0 0 922062500 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1497Value
def ProductNode1498 : WideExact := (word 922062500 0 0 0 0 0 0 0) ^ 2
theorem ProductNode1498Value : ProductNode1498 = (word 486236287 0 0 0 0 0 0 0) := by
  unfold ProductNode1498
  have hp := ProductNode1497Value
  change ((word 922062500 0 0 0 0 0 0 0)) ^ 1 = (word 922062500 0 0 0 0 0 0 0) at hp
  change (word 922062500 0 0 0 0 0 0 0) ^ 1 = (word 922062500 0 0 0 0 0 0 0) at hp
  exact product_power (word 922062500 0 0 0 0 0 0 0) (word 922062500 0 0 0 0 0 0 0) (word 486236287 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 922062500 0 0 0 0 0 0 0 922062500 0 0 0 0 0 0 0 486236287 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1498Value
def ProductNode1499 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1498
theorem ProductNode1499Value : ProductNode1499 = (word 972472574 0 0 0 0 0 0 0) := by
  unfold ProductNode1499
  rw [ProductNode1498Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 486236287 0 0 0 0 0 0 0 972472574 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1499Value
end AspisRefine.PinnedArithmetic
