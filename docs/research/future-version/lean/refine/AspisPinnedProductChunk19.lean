import AspisPinnedProductChunk18
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1
attribute [local irreducible] word
def ProductNode1425 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1424
theorem ProductNode1425Value : ProductNode1425 = (word 1609399017 0 0 0 0 0 0 0) := by
  unfold ProductNode1425
  rw [ProductNode1424Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1878441332 0 0 0 0 0 0 0 1609399017 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1425Value
def ProductNode1426 : WideExact := ProductNode1425 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1426Value : ProductNode1426 = (word 1609399016 0 0 0 0 0 0 0) := by
  unfold ProductNode1426
  rw [ProductNode1425Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1609399016 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1609399017 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1426Value
def ProductNode1427 : WideExact := ProductNode1426 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1427Value : ProductNode1427 = (word 1609399015 0 0 0 0 0 0 0) := by
  unfold ProductNode1427
  rw [ProductNode1426Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1609399015 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1609399016 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1427Value
def ProductNode1428 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode1427
theorem ProductNode1428Value : ProductNode1428 = (word 27062591 2119137926 1418109990 1867463981 0 0 0 0) := by
  unfold ProductNode1428
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode1427Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 1609399015 0 0 0 0 0 0 0 27062591 2119137926 1418109990 1867463981 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1428Value
def ProductNode1429 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1428
theorem ProductNode1429Value : ProductNode1429 = (word 27062592 2119137926 1418109990 1867463981 0 0 0 0) := by
  unfold ProductNode1429
  rw [ProductNode1428Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 27062591 2119137926 1418109990 1867463981 0 0 0 0 27062592 2119137926 1418109990 1867463981 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1429Value
def ProductNode1430 : WideExact := ProductNode1426 ^ 0
theorem ProductNode1430Value : ProductNode1430 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1430
  rw [ProductNode1426Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1430Value
def ProductNode1431 : WideExact := ProductNode1426 ^ 1
theorem ProductNode1431Value : ProductNode1431 = (word 1609399016 0 0 0 0 0 0 0) := by
  unfold ProductNode1431
  have hp := ProductNode1430Value
  change (ProductNode1426) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1426Value] at hp
  rw [ProductNode1426Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1609399016 0 0 0 0 0 0 0 1609399016 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1431Value
def ProductNode1432 : WideExact := ProductNode1426 ^ 2
theorem ProductNode1432Value : ProductNode1432 = (word 1148595530 0 0 0 0 0 0 0) := by
  unfold ProductNode1432
  have hp := ProductNode1431Value
  change (ProductNode1426) ^ 1 = (word 1609399016 0 0 0 0 0 0 0) at hp
  rw [ProductNode1426Value] at hp
  rw [ProductNode1426Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1609399016 0 0 0 0 0 0 0 1609399016 0 0 0 0 0 0 0 1148595530 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1432Value
def ProductNode1433 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1432
theorem ProductNode1433Value : ProductNode1433 = (word 149707413 0 0 0 0 0 0 0) := by
  unfold ProductNode1433
  rw [ProductNode1432Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1148595530 0 0 0 0 0 0 0 149707413 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1433Value
def ProductNode1434 : WideExact := ProductNode1433 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1434Value : ProductNode1434 = (word 149707412 0 0 0 0 0 0 0) := by
  unfold ProductNode1434
  rw [ProductNode1433Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 149707412 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 149707413 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1434Value
def ProductNode1435 : WideExact := ProductNode1434 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1435Value : ProductNode1435 = (word 149707411 0 0 0 0 0 0 0) := by
  unfold ProductNode1435
  rw [ProductNode1434Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 149707411 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 149707412 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1435Value
def ProductNode1436 : WideExact := (LiteralOpeningView.eK Final05Point) * ProductNode1435
theorem ProductNode1436Value : ProductNode1436 = (word 1927557630 539729152 1853575945 1198433623 0 0 0 0) := by
  unfold ProductNode1436
  rw [show (LiteralOpeningView.eK Final05Point) = (word 639854340 1505613629 721457992 715650501 0 0 0 0) from rfl]
  rw [ProductNode1435Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 149707411 0 0 0 0 0 0 0 1927557630 539729152 1853575945 1198433623 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1436Value
def ProductNode1437 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1436
theorem ProductNode1437Value : ProductNode1437 = (word 1927557631 539729152 1853575945 1198433623 0 0 0 0) := by
  unfold ProductNode1437
  rw [ProductNode1436Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1927557630 539729152 1853575945 1198433623 0 0 0 0 1927557631 539729152 1853575945 1198433623 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1437Value
def ProductNode1438 : WideExact := ProductNode1434 ^ 0
theorem ProductNode1438Value : ProductNode1438 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1438
  rw [ProductNode1434Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1438Value
def ProductNode1439 : WideExact := ProductNode1434 ^ 1
theorem ProductNode1439Value : ProductNode1439 = (word 149707412 0 0 0 0 0 0 0) := by
  unfold ProductNode1439
  have hp := ProductNode1438Value
  change (ProductNode1434) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1434Value] at hp
  rw [ProductNode1434Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 149707412 0 0 0 0 0 0 0 149707412 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1439Value
def ProductNode1440 : WideExact := ProductNode1434 ^ 2
theorem ProductNode1440Value : ProductNode1440 = (word 1636541776 0 0 0 0 0 0 0) := by
  unfold ProductNode1440
  have hp := ProductNode1439Value
  change (ProductNode1434) ^ 1 = (word 149707412 0 0 0 0 0 0 0) at hp
  rw [ProductNode1434Value] at hp
  rw [ProductNode1434Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 149707412 0 0 0 0 0 0 0 149707412 0 0 0 0 0 0 0 1636541776 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1440Value
def ProductNode1441 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1440
theorem ProductNode1441Value : ProductNode1441 = (word 1125599905 0 0 0 0 0 0 0) := by
  unfold ProductNode1441
  rw [ProductNode1440Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1636541776 0 0 0 0 0 0 0 1125599905 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1441Value
def ProductNode1442 : WideExact := ProductNode1441 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1442Value : ProductNode1442 = (word 1125599904 0 0 0 0 0 0 0) := by
  unfold ProductNode1442
  rw [ProductNode1441Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1125599904 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1125599905 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1442Value
def ProductNode1443 : WideExact := ProductNode1437 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode1443Value : ProductNode1443 = (word 1927557631 539729152 1853575945 1198433623 0 0 0 0) := by
  unfold ProductNode1443
  rw [ProductNode1437Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode1443Value
def ProductNode1444 : WideExact := ProductNode1429 * ProductNode1443
theorem ProductNode1444Value : ProductNode1444 = (word 1038520114 764161733 1694920427 571720633 0 0 0 0) := by
  unfold ProductNode1444
  rw [ProductNode1429Value,ProductNode1443Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 27062592 2119137926 1418109990 1867463981 0 0 0 0 1927557631 539729152 1853575945 1198433623 0 0 0 0 1038520114 764161733 1694920427 571720633 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1444Value
def ProductNode1445 : WideExact := ProductNode1421 * ProductNode1444
theorem ProductNode1445Value : ProductNode1445 = (word 201538469 826248864 561233786 1860184173 0 0 0 0) := by
  unfold ProductNode1445
  rw [ProductNode1421Value,ProductNode1444Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1161406654 1886415495 337355998 2068437967 0 0 0 0 1038520114 764161733 1694920427 571720633 0 0 0 0 201538469 826248864 561233786 1860184173 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1445Value
def ProductNode1446 : WideExact := ProductNode1413 * ProductNode1445
theorem ProductNode1446Value : ProductNode1446 = (word 1348326577 1509681967 1600843209 1096171770 0 0 0 0) := by
  unfold ProductNode1446
  rw [ProductNode1413Value,ProductNode1445Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 243073447 1886779940 2111128282 1137093179 0 0 0 0 201538469 826248864 561233786 1860184173 0 0 0 0 1348326577 1509681967 1600843209 1096171770 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1446Value
def ProductNode1447 : WideExact := ProductNode1405 * ProductNode1446
theorem ProductNode1447Value : ProductNode1447 = (word 2026747672 1487973094 1041722573 1269094366 0 0 0 0) := by
  unfold ProductNode1447
  rw [ProductNode1405Value,ProductNode1446Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1201877736 700952555 348600726 22872044 0 0 0 0 1348326577 1509681967 1600843209 1096171770 0 0 0 0 2026747672 1487973094 1041722573 1269094366 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1447Value
def ProductNode1448 : WideExact := ProductNode1397 * ProductNode1447
theorem ProductNode1448Value : ProductNode1448 = (word 190717858 1868861947 393817842 1086575868 0 0 0 0) := by
  unfold ProductNode1448
  rw [ProductNode1397Value,ProductNode1447Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1706251406 236716461 444580265 1789945784 0 0 0 0 2026747672 1487973094 1041722573 1269094366 0 0 0 0 190717858 1868861947 393817842 1086575868 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1448Value
def ProductNode1449 : WideExact := (word 1816126438 0 0 0 0 0 0 0) ^ 0
theorem ProductNode1449Value : ProductNode1449 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1449
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1449Value
def ProductNode1450 : WideExact := (word 1816126438 0 0 0 0 0 0 0) ^ 1
theorem ProductNode1450Value : ProductNode1450 = (word 1816126438 0 0 0 0 0 0 0) := by
  unfold ProductNode1450
  have hp := ProductNode1449Value
  change ((word 1816126438 0 0 0 0 0 0 0)) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 1816126438 0 0 0 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1816126438 0 0 0 0 0 0 0 1816126438 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1450Value
def ProductNode1451 : WideExact := (word 1816126438 0 0 0 0 0 0 0) ^ 2
theorem ProductNode1451Value : ProductNode1451 = (word 1637983004 0 0 0 0 0 0 0) := by
  unfold ProductNode1451
  have hp := ProductNode1450Value
  change ((word 1816126438 0 0 0 0 0 0 0)) ^ 1 = (word 1816126438 0 0 0 0 0 0 0) at hp
  change (word 1816126438 0 0 0 0 0 0 0) ^ 1 = (word 1816126438 0 0 0 0 0 0 0) at hp
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1816126438 0 0 0 0 0 0 0 1816126438 0 0 0 0 0 0 0 1637983004 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1451Value
def ProductNode1452 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1451
theorem ProductNode1452Value : ProductNode1452 = (word 1128482361 0 0 0 0 0 0 0) := by
  unfold ProductNode1452
  rw [ProductNode1451Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1637983004 0 0 0 0 0 0 0 1128482361 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1452Value
def ProductNode1453 : WideExact := ProductNode1452 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1453Value : ProductNode1453 = (word 1128482360 0 0 0 0 0 0 0) := by
  unfold ProductNode1453
  rw [ProductNode1452Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1128482360 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1128482361 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1453Value
def ProductNode1454 : WideExact := ProductNode1453 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1454Value : ProductNode1454 = (word 1128482359 0 0 0 0 0 0 0) := by
  unfold ProductNode1454
  rw [ProductNode1453Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1128482359 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1128482360 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1454Value
def ProductNode1455 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode1454
theorem ProductNode1455Value : ProductNode1455 = (word 459129899 1949300817 731165889 746003798 0 0 0 0) := by
  unfold ProductNode1455
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode1454Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 1128482359 0 0 0 0 0 0 0 459129899 1949300817 731165889 746003798 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1455Value
def ProductNode1456 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1455
theorem ProductNode1456Value : ProductNode1456 = (word 459129900 1949300817 731165889 746003798 0 0 0 0) := by
  unfold ProductNode1456
  rw [ProductNode1455Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 459129899 1949300817 731165889 746003798 0 0 0 0 459129900 1949300817 731165889 746003798 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1456Value
def ProductNode1457 : WideExact := ProductNode1453 ^ 0
theorem ProductNode1457Value : ProductNode1457 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1457
  rw [ProductNode1453Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1457Value
def ProductNode1458 : WideExact := ProductNode1453 ^ 1
theorem ProductNode1458Value : ProductNode1458 = (word 1128482360 0 0 0 0 0 0 0) := by
  unfold ProductNode1458
  have hp := ProductNode1457Value
  change (ProductNode1453) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1453Value] at hp
  rw [ProductNode1453Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1128482360 0 0 0 0 0 0 0 1128482360 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1458Value
def ProductNode1459 : WideExact := ProductNode1453 ^ 2
theorem ProductNode1459Value : ProductNode1459 = (word 1206598942 0 0 0 0 0 0 0) := by
  unfold ProductNode1459
  have hp := ProductNode1458Value
  change (ProductNode1453) ^ 1 = (word 1128482360 0 0 0 0 0 0 0) at hp
  rw [ProductNode1453Value] at hp
  rw [ProductNode1453Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1128482360 0 0 0 0 0 0 0 1128482360 0 0 0 0 0 0 0 1206598942 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1459Value
def ProductNode1460 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1459
theorem ProductNode1460Value : ProductNode1460 = (word 265714237 0 0 0 0 0 0 0) := by
  unfold ProductNode1460
  rw [ProductNode1459Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1206598942 0 0 0 0 0 0 0 265714237 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1460Value
def ProductNode1461 : WideExact := ProductNode1460 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1461Value : ProductNode1461 = (word 265714236 0 0 0 0 0 0 0) := by
  unfold ProductNode1461
  rw [ProductNode1460Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 265714236 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 265714237 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1461Value
def ProductNode1462 : WideExact := ProductNode1461 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1462Value : ProductNode1462 = (word 265714235 0 0 0 0 0 0 0) := by
  unfold ProductNode1462
  rw [ProductNode1461Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 265714235 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 265714236 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1462Value
def ProductNode1463 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode1462
theorem ProductNode1463Value : ProductNode1463 = (word 352040366 858275683 1000916620 1791788466 0 0 0 0) := by
  unfold ProductNode1463
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode1462Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 265714235 0 0 0 0 0 0 0 352040366 858275683 1000916620 1791788466 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1463Value
def ProductNode1464 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1463
theorem ProductNode1464Value : ProductNode1464 = (word 352040367 858275683 1000916620 1791788466 0 0 0 0) := by
  unfold ProductNode1464
  rw [ProductNode1463Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 352040366 858275683 1000916620 1791788466 0 0 0 0 352040367 858275683 1000916620 1791788466 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1464Value
def ProductNode1465 : WideExact := ProductNode1461 ^ 0
theorem ProductNode1465Value : ProductNode1465 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1465
  rw [ProductNode1461Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1465Value
def ProductNode1466 : WideExact := ProductNode1461 ^ 1
theorem ProductNode1466Value : ProductNode1466 = (word 265714236 0 0 0 0 0 0 0) := by
  unfold ProductNode1466
  have hp := ProductNode1465Value
  change (ProductNode1461) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1461Value] at hp
  rw [ProductNode1461Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 265714236 0 0 0 0 0 0 0 265714236 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1466Value
def ProductNode1467 : WideExact := ProductNode1461 ^ 2
theorem ProductNode1467Value : ProductNode1467 = (word 547547671 0 0 0 0 0 0 0) := by
  unfold ProductNode1467
  have hp := ProductNode1466Value
  change (ProductNode1461) ^ 1 = (word 265714236 0 0 0 0 0 0 0) at hp
  rw [ProductNode1461Value] at hp
  rw [ProductNode1461Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 265714236 0 0 0 0 0 0 0 265714236 0 0 0 0 0 0 0 547547671 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1467Value
def ProductNode1468 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1467
theorem ProductNode1468Value : ProductNode1468 = (word 1095095342 0 0 0 0 0 0 0) := by
  unfold ProductNode1468
  rw [ProductNode1467Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 547547671 0 0 0 0 0 0 0 1095095342 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1468Value
def ProductNode1469 : WideExact := ProductNode1468 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1469Value : ProductNode1469 = (word 1095095341 0 0 0 0 0 0 0) := by
  unfold ProductNode1469
  rw [ProductNode1468Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1095095341 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1095095342 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1469Value
def ProductNode1470 : WideExact := ProductNode1469 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1470Value : ProductNode1470 = (word 1095095340 0 0 0 0 0 0 0) := by
  unfold ProductNode1470
  rw [ProductNode1469Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1095095340 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1095095341 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1470Value
def ProductNode1471 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode1470
theorem ProductNode1471Value : ProductNode1471 = (word 855831444 168562669 1116706999 1928338039 0 0 0 0) := by
  unfold ProductNode1471
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode1470Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 1095095340 0 0 0 0 0 0 0 855831444 168562669 1116706999 1928338039 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1471Value
def ProductNode1472 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1471
theorem ProductNode1472Value : ProductNode1472 = (word 855831445 168562669 1116706999 1928338039 0 0 0 0) := by
  unfold ProductNode1472
  rw [ProductNode1471Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 855831444 168562669 1116706999 1928338039 0 0 0 0 855831445 168562669 1116706999 1928338039 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1472Value
def ProductNode1473 : WideExact := ProductNode1469 ^ 0
theorem ProductNode1473Value : ProductNode1473 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1473
  rw [ProductNode1469Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1473Value
def ProductNode1474 : WideExact := ProductNode1469 ^ 1
theorem ProductNode1474Value : ProductNode1474 = (word 1095095341 0 0 0 0 0 0 0) := by
  unfold ProductNode1474
  have hp := ProductNode1473Value
  change (ProductNode1469) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1469Value] at hp
  rw [ProductNode1469Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1095095341 0 0 0 0 0 0 0 1095095341 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1474Value
def ProductNode1475 : WideExact := ProductNode1469 ^ 2
theorem ProductNode1475Value : ProductNode1475 = (word 191209855 0 0 0 0 0 0 0) := by
  unfold ProductNode1475
  have hp := ProductNode1474Value
  change (ProductNode1469) ^ 1 = (word 1095095341 0 0 0 0 0 0 0) at hp
  rw [ProductNode1469Value] at hp
  rw [ProductNode1469Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1095095341 0 0 0 0 0 0 0 1095095341 0 0 0 0 0 0 0 191209855 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1475Value
def ProductNode1476 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1475
theorem ProductNode1476Value : ProductNode1476 = (word 382419710 0 0 0 0 0 0 0) := by
  unfold ProductNode1476
  rw [ProductNode1475Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 191209855 0 0 0 0 0 0 0 382419710 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1476Value
def ProductNode1477 : WideExact := ProductNode1476 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1477Value : ProductNode1477 = (word 382419709 0 0 0 0 0 0 0) := by
  unfold ProductNode1477
  rw [ProductNode1476Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 382419709 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 382419710 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1477Value
def ProductNode1478 : WideExact := ProductNode1477 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1478Value : ProductNode1478 = (word 382419708 0 0 0 0 0 0 0) := by
  unfold ProductNode1478
  rw [ProductNode1477Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 382419708 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 382419709 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1478Value
def ProductNode1479 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode1478
theorem ProductNode1479Value : ProductNode1479 = (word 1602527139 1545159330 786947736 805329963 0 0 0 0) := by
  unfold ProductNode1479
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode1478Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 382419708 0 0 0 0 0 0 0 1602527139 1545159330 786947736 805329963 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1479Value
def ProductNode1480 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1479
theorem ProductNode1480Value : ProductNode1480 = (word 1602527140 1545159330 786947736 805329963 0 0 0 0) := by
  unfold ProductNode1480
  rw [ProductNode1479Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1602527139 1545159330 786947736 805329963 0 0 0 0 1602527140 1545159330 786947736 805329963 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1480Value
def ProductNode1481 : WideExact := ProductNode1477 ^ 0
theorem ProductNode1481Value : ProductNode1481 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1481
  rw [ProductNode1477Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1481Value
def ProductNode1482 : WideExact := ProductNode1477 ^ 1
theorem ProductNode1482Value : ProductNode1482 = (word 382419709 0 0 0 0 0 0 0) := by
  unfold ProductNode1482
  have hp := ProductNode1481Value
  change (ProductNode1477) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1477Value] at hp
  rw [ProductNode1477Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 382419709 0 0 0 0 0 0 0 382419709 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1482Value
def ProductNode1483 : WideExact := ProductNode1477 ^ 2
theorem ProductNode1483Value : ProductNode1483 = (word 1322553302 0 0 0 0 0 0 0) := by
  unfold ProductNode1483
  have hp := ProductNode1482Value
  change (ProductNode1477) ^ 1 = (word 382419709 0 0 0 0 0 0 0) at hp
  rw [ProductNode1477Value] at hp
  rw [ProductNode1477Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 382419709 0 0 0 0 0 0 0 382419709 0 0 0 0 0 0 0 1322553302 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1483Value
def ProductNode1484 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1483
theorem ProductNode1484Value : ProductNode1484 = (word 497622957 0 0 0 0 0 0 0) := by
  unfold ProductNode1484
  rw [ProductNode1483Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1322553302 0 0 0 0 0 0 0 497622957 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1484Value
def ProductNode1485 : WideExact := ProductNode1484 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1485Value : ProductNode1485 = (word 497622956 0 0 0 0 0 0 0) := by
  unfold ProductNode1485
  rw [ProductNode1484Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 497622956 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 497622957 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1485Value
def ProductNode1486 : WideExact := ProductNode1485 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1486Value : ProductNode1486 = (word 497622955 0 0 0 0 0 0 0) := by
  unfold ProductNode1486
  rw [ProductNode1485Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 497622955 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 497622956 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1486Value
def ProductNode1487 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode1486
theorem ProductNode1487Value : ProductNode1487 = (word 832296666 197682420 1357512722 283132314 0 0 0 0) := by
  unfold ProductNode1487
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode1486Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 497622955 0 0 0 0 0 0 0 832296666 197682420 1357512722 283132314 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1487Value
def ProductNode1488 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1487
theorem ProductNode1488Value : ProductNode1488 = (word 832296667 197682420 1357512722 283132314 0 0 0 0) := by
  unfold ProductNode1488
  rw [ProductNode1487Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 832296666 197682420 1357512722 283132314 0 0 0 0 832296667 197682420 1357512722 283132314 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1488Value
def ProductNode1489 : WideExact := ProductNode1485 ^ 0
theorem ProductNode1489Value : ProductNode1489 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1489
  rw [ProductNode1485Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1489Value
def ProductNode1490 : WideExact := ProductNode1485 ^ 1
theorem ProductNode1490Value : ProductNode1490 = (word 497622956 0 0 0 0 0 0 0) := by
  unfold ProductNode1490
  have hp := ProductNode1489Value
  change (ProductNode1485) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1485Value] at hp
  rw [ProductNode1485Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 497622956 0 0 0 0 0 0 0 497622956 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1490Value
def ProductNode1491 : WideExact := ProductNode1485 ^ 2
theorem ProductNode1491Value : ProductNode1491 = (word 1407360351 0 0 0 0 0 0 0) := by
  unfold ProductNode1491
  have hp := ProductNode1490Value
  change (ProductNode1485) ^ 1 = (word 497622956 0 0 0 0 0 0 0) at hp
  rw [ProductNode1485Value] at hp
  rw [ProductNode1485Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 497622956 0 0 0 0 0 0 0 497622956 0 0 0 0 0 0 0 1407360351 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1491Value
def ProductNode1492 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1491
theorem ProductNode1492Value : ProductNode1492 = (word 667237055 0 0 0 0 0 0 0) := by
  unfold ProductNode1492
  rw [ProductNode1491Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1407360351 0 0 0 0 0 0 0 667237055 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1492Value
def ProductNode1493 : WideExact := ProductNode1492 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1493Value : ProductNode1493 = (word 667237054 0 0 0 0 0 0 0) := by
  unfold ProductNode1493
  rw [ProductNode1492Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 667237054 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 667237055 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1493Value
def ProductNode1494 : WideExact := ProductNode1493 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1494Value : ProductNode1494 = (word 667237053 0 0 0 0 0 0 0) := by
  unfold ProductNode1494
  rw [ProductNode1493Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 667237053 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 667237054 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1494Value
def ProductNode1495 : WideExact := (LiteralOpeningView.eK Final05Point) * ProductNode1494
theorem ProductNode1495Value : ProductNode1495 = (word 459768660 1287575801 1016036262 1015610214 0 0 0 0) := by
  unfold ProductNode1495
  rw [show (LiteralOpeningView.eK Final05Point) = (word 639854340 1505613629 721457992 715650501 0 0 0 0) from rfl]
  rw [ProductNode1494Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 667237053 0 0 0 0 0 0 0 459768660 1287575801 1016036262 1015610214 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1495Value
def ProductNode1496 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1495
theorem ProductNode1496Value : ProductNode1496 = (word 459768661 1287575801 1016036262 1015610214 0 0 0 0) := by
  unfold ProductNode1496
  rw [ProductNode1495Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 459768660 1287575801 1016036262 1015610214 0 0 0 0 459768661 1287575801 1016036262 1015610214 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1496Value
def ProductNode1497 : WideExact := ProductNode1493 ^ 0
theorem ProductNode1497Value : ProductNode1497 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1497
  rw [ProductNode1493Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1497Value
def ProductNode1498 : WideExact := ProductNode1493 ^ 1
theorem ProductNode1498Value : ProductNode1498 = (word 667237054 0 0 0 0 0 0 0) := by
  unfold ProductNode1498
  have hp := ProductNode1497Value
  change (ProductNode1493) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1493Value] at hp
  rw [ProductNode1493Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 667237054 0 0 0 0 0 0 0 667237054 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1498Value
def ProductNode1499 : WideExact := ProductNode1493 ^ 2
theorem ProductNode1499Value : ProductNode1499 = (word 1715602614 0 0 0 0 0 0 0) := by
  unfold ProductNode1499
  have hp := ProductNode1498Value
  change (ProductNode1493) ^ 1 = (word 667237054 0 0 0 0 0 0 0) at hp
  rw [ProductNode1493Value] at hp
  rw [ProductNode1493Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 667237054 0 0 0 0 0 0 0 667237054 0 0 0 0 0 0 0 1715602614 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1499Value
end AspisRefine.PinnedArithmetic
