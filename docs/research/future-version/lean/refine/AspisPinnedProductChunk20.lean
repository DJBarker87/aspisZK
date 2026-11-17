import AspisPinnedProductChunk19
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1
def ProductNode1500 : WideExact := ProductNode1499 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1500Value : ProductNode1500 = (word 972472573 0 0 0 0 0 0 0) := by
  unfold ProductNode1500
  rw [ProductNode1499Value]
  exact product_sub (word 972472574 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 972472573 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 972472573 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 972472574 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1500Value
def ProductNode1501 : WideExact := ProductNode1500 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1501Value : ProductNode1501 = (word 972472572 0 0 0 0 0 0 0) := by
  unfold ProductNode1501
  rw [ProductNode1500Value]
  exact product_sub (word 972472573 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 972472572 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 972472572 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 972472573 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1501Value
def ProductNode1502 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode1501
theorem ProductNode1502Value : ProductNode1502 = (word 1886535524 1194819061 56891591 1252430793 0 0 0 0) := by
  unfold ProductNode1502
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode1501Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 972472572 0 0 0 0 0 0 0 1886535524 1194819061 56891591 1252430793 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1502Value
def ProductNode1503 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1502
theorem ProductNode1503Value : ProductNode1503 = (word 1886535525 1194819061 56891591 1252430793 0 0 0 0) := by
  unfold ProductNode1503
  rw [ProductNode1502Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1886535524 1194819061 56891591 1252430793 0 0 0 0 1886535525 1194819061 56891591 1252430793 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1503Value
def ProductNode1504 : WideExact := ProductNode1500 ^ 0
theorem ProductNode1504Value : ProductNode1504 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1504
  rw [ProductNode1500Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1504Value
def ProductNode1505 : WideExact := ProductNode1500 ^ 1
theorem ProductNode1505Value : ProductNode1505 = (word 972472573 0 0 0 0 0 0 0) := by
  unfold ProductNode1505
  have hp := ProductNode1504Value
  change (ProductNode1500) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1500Value] at hp
  rw [ProductNode1500Value]
  exact product_power (word 972472573 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 972472573 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 972472573 0 0 0 0 0 0 0 972472573 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1505Value
def ProductNode1506 : WideExact := ProductNode1500 ^ 2
theorem ProductNode1506Value : ProductNode1506 = (word 1006115225 0 0 0 0 0 0 0) := by
  unfold ProductNode1506
  have hp := ProductNode1505Value
  change (ProductNode1500) ^ 1 = (word 972472573 0 0 0 0 0 0 0) at hp
  rw [ProductNode1500Value] at hp
  rw [ProductNode1500Value]
  exact product_power (word 972472573 0 0 0 0 0 0 0) (word 972472573 0 0 0 0 0 0 0) (word 1006115225 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 972472573 0 0 0 0 0 0 0 972472573 0 0 0 0 0 0 0 1006115225 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1506Value
def ProductNode1507 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1506
theorem ProductNode1507Value : ProductNode1507 = (word 2012230450 0 0 0 0 0 0 0) := by
  unfold ProductNode1507
  rw [ProductNode1506Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1006115225 0 0 0 0 0 0 0 2012230450 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1507Value
def ProductNode1508 : WideExact := ProductNode1507 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1508Value : ProductNode1508 = (word 2012230449 0 0 0 0 0 0 0) := by
  unfold ProductNode1508
  rw [ProductNode1507Value]
  exact product_sub (word 2012230450 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 2012230449 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 2012230449 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2012230450 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1508Value
def ProductNode1509 : WideExact := ProductNode1508 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1509Value : ProductNode1509 = (word 2012230448 0 0 0 0 0 0 0) := by
  unfold ProductNode1509
  rw [ProductNode1508Value]
  exact product_sub (word 2012230449 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 2012230448 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 2012230448 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2012230449 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1509Value
def ProductNode1510 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode1509
theorem ProductNode1510Value : ProductNode1510 = (word 1216848102 2042154033 234720808 1243759009 0 0 0 0) := by
  unfold ProductNode1510
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode1509Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 2012230448 0 0 0 0 0 0 0 1216848102 2042154033 234720808 1243759009 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1510Value
def ProductNode1511 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1510
theorem ProductNode1511Value : ProductNode1511 = (word 1216848103 2042154033 234720808 1243759009 0 0 0 0) := by
  unfold ProductNode1511
  rw [ProductNode1510Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1216848102 2042154033 234720808 1243759009 0 0 0 0 1216848103 2042154033 234720808 1243759009 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1511Value
def ProductNode1512 : WideExact := ProductNode1508 ^ 0
theorem ProductNode1512Value : ProductNode1512 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1512
  rw [ProductNode1508Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1512Value
def ProductNode1513 : WideExact := ProductNode1508 ^ 1
theorem ProductNode1513Value : ProductNode1513 = (word 2012230449 0 0 0 0 0 0 0) := by
  unfold ProductNode1513
  have hp := ProductNode1512Value
  change (ProductNode1508) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1508Value] at hp
  rw [ProductNode1508Value]
  exact product_power (word 2012230449 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 2012230449 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2012230449 0 0 0 0 0 0 0 2012230449 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1513Value
def ProductNode1514 : WideExact := ProductNode1508 ^ 2
theorem ProductNode1514Value : ProductNode1514 = (word 75428177 0 0 0 0 0 0 0) := by
  unfold ProductNode1514
  have hp := ProductNode1513Value
  change (ProductNode1508) ^ 1 = (word 2012230449 0 0 0 0 0 0 0) at hp
  rw [ProductNode1508Value] at hp
  rw [ProductNode1508Value]
  exact product_power (word 2012230449 0 0 0 0 0 0 0) (word 2012230449 0 0 0 0 0 0 0) (word 75428177 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2012230449 0 0 0 0 0 0 0 2012230449 0 0 0 0 0 0 0 75428177 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1514Value
def ProductNode1515 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1514
theorem ProductNode1515Value : ProductNode1515 = (word 150856354 0 0 0 0 0 0 0) := by
  unfold ProductNode1515
  rw [ProductNode1514Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 75428177 0 0 0 0 0 0 0 150856354 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1515Value
def ProductNode1516 : WideExact := ProductNode1515 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1516Value : ProductNode1516 = (word 150856353 0 0 0 0 0 0 0) := by
  unfold ProductNode1516
  rw [ProductNode1515Value]
  exact product_sub (word 150856354 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 150856353 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 150856353 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 150856354 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1516Value
def ProductNode1517 : WideExact := ProductNode1516 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1517Value : ProductNode1517 = (word 150856352 0 0 0 0 0 0 0) := by
  unfold ProductNode1517
  rw [ProductNode1516Value]
  exact product_sub (word 150856353 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 150856352 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 150856352 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 150856353 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1517Value
def ProductNode1518 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode1517
theorem ProductNode1518Value : ProductNode1518 = (word 1433245650 280978576 1923578272 45098320 0 0 0 0) := by
  unfold ProductNode1518
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode1517Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 150856352 0 0 0 0 0 0 0 1433245650 280978576 1923578272 45098320 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1518Value
def ProductNode1519 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1518
theorem ProductNode1519Value : ProductNode1519 = (word 1433245651 280978576 1923578272 45098320 0 0 0 0) := by
  unfold ProductNode1519
  rw [ProductNode1518Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1433245650 280978576 1923578272 45098320 0 0 0 0 1433245651 280978576 1923578272 45098320 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1519Value
def ProductNode1520 : WideExact := ProductNode1516 ^ 0
theorem ProductNode1520Value : ProductNode1520 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1520
  rw [ProductNode1516Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1520Value
def ProductNode1521 : WideExact := ProductNode1516 ^ 1
theorem ProductNode1521Value : ProductNode1521 = (word 150856353 0 0 0 0 0 0 0) := by
  unfold ProductNode1521
  have hp := ProductNode1520Value
  change (ProductNode1516) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1516Value] at hp
  rw [ProductNode1516Value]
  exact product_power (word 150856353 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 150856353 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 150856353 0 0 0 0 0 0 0 150856353 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1521Value
def ProductNode1522 : WideExact := ProductNode1516 ^ 2
theorem ProductNode1522Value : ProductNode1522 = (word 1266441512 0 0 0 0 0 0 0) := by
  unfold ProductNode1522
  have hp := ProductNode1521Value
  change (ProductNode1516) ^ 1 = (word 150856353 0 0 0 0 0 0 0) at hp
  rw [ProductNode1516Value] at hp
  rw [ProductNode1516Value]
  exact product_power (word 150856353 0 0 0 0 0 0 0) (word 150856353 0 0 0 0 0 0 0) (word 1266441512 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 150856353 0 0 0 0 0 0 0 150856353 0 0 0 0 0 0 0 1266441512 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1522Value
def ProductNode1523 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1522
theorem ProductNode1523Value : ProductNode1523 = (word 385399377 0 0 0 0 0 0 0) := by
  unfold ProductNode1523
  rw [ProductNode1522Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1266441512 0 0 0 0 0 0 0 385399377 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1523Value
def ProductNode1524 : WideExact := ProductNode1523 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1524Value : ProductNode1524 = (word 385399376 0 0 0 0 0 0 0) := by
  unfold ProductNode1524
  rw [ProductNode1523Value]
  exact product_sub (word 385399377 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 385399376 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 385399376 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 385399377 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1524Value
def ProductNode1525 : WideExact := ProductNode1524 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1525Value : ProductNode1525 = (word 385399375 0 0 0 0 0 0 0) := by
  unfold ProductNode1525
  rw [ProductNode1524Value]
  exact product_sub (word 385399376 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 385399375 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 385399375 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 385399376 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1525Value
def ProductNode1526 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode1525
theorem ProductNode1526Value : ProductNode1526 = (word 590033460 1891122313 1776459350 1819438087 0 0 0 0) := by
  unfold ProductNode1526
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode1525Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 385399375 0 0 0 0 0 0 0 590033460 1891122313 1776459350 1819438087 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1526Value
def ProductNode1527 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1526
theorem ProductNode1527Value : ProductNode1527 = (word 590033461 1891122313 1776459350 1819438087 0 0 0 0) := by
  unfold ProductNode1527
  rw [ProductNode1526Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 590033460 1891122313 1776459350 1819438087 0 0 0 0 590033461 1891122313 1776459350 1819438087 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1527Value
def ProductNode1528 : WideExact := ProductNode1524 ^ 0
theorem ProductNode1528Value : ProductNode1528 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1528
  rw [ProductNode1524Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1528Value
def ProductNode1529 : WideExact := ProductNode1524 ^ 1
theorem ProductNode1529Value : ProductNode1529 = (word 385399376 0 0 0 0 0 0 0) := by
  unfold ProductNode1529
  have hp := ProductNode1528Value
  change (ProductNode1524) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1524Value] at hp
  rw [ProductNode1524Value]
  exact product_power (word 385399376 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 385399376 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 385399376 0 0 0 0 0 0 0 385399376 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1529Value
def ProductNode1530 : WideExact := ProductNode1524 ^ 2
theorem ProductNode1530Value : ProductNode1530 = (word 1186446430 0 0 0 0 0 0 0) := by
  unfold ProductNode1530
  have hp := ProductNode1529Value
  change (ProductNode1524) ^ 1 = (word 385399376 0 0 0 0 0 0 0) at hp
  rw [ProductNode1524Value] at hp
  rw [ProductNode1524Value]
  exact product_power (word 385399376 0 0 0 0 0 0 0) (word 385399376 0 0 0 0 0 0 0) (word 1186446430 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 385399376 0 0 0 0 0 0 0 385399376 0 0 0 0 0 0 0 1186446430 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1530Value
def ProductNode1531 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1530
theorem ProductNode1531Value : ProductNode1531 = (word 225409213 0 0 0 0 0 0 0) := by
  unfold ProductNode1531
  rw [ProductNode1530Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1186446430 0 0 0 0 0 0 0 225409213 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1531Value
def ProductNode1532 : WideExact := ProductNode1531 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1532Value : ProductNode1532 = (word 225409212 0 0 0 0 0 0 0) := by
  unfold ProductNode1532
  rw [ProductNode1531Value]
  exact product_sub (word 225409213 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 225409212 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 225409212 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 225409213 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1532Value
def ProductNode1533 : WideExact := ProductNode1532 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1533Value : ProductNode1533 = (word 225409211 0 0 0 0 0 0 0) := by
  unfold ProductNode1533
  rw [ProductNode1532Value]
  exact product_sub (word 225409212 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 225409211 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 225409211 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 225409212 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1533Value
def ProductNode1534 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode1533
theorem ProductNode1534Value : ProductNode1534 = (word 1848631798 1335016915 996030444 100450087 0 0 0 0) := by
  unfold ProductNode1534
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode1533Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 225409211 0 0 0 0 0 0 0 1848631798 1335016915 996030444 100450087 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1534Value
def ProductNode1535 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1534
theorem ProductNode1535Value : ProductNode1535 = (word 1848631799 1335016915 996030444 100450087 0 0 0 0) := by
  unfold ProductNode1535
  rw [ProductNode1534Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1848631798 1335016915 996030444 100450087 0 0 0 0 1848631799 1335016915 996030444 100450087 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1535Value
def ProductNode1536 : WideExact := ProductNode1532 ^ 0
theorem ProductNode1536Value : ProductNode1536 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1536
  rw [ProductNode1532Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1536Value
def ProductNode1537 : WideExact := ProductNode1532 ^ 1
theorem ProductNode1537Value : ProductNode1537 = (word 225409212 0 0 0 0 0 0 0) := by
  unfold ProductNode1537
  have hp := ProductNode1536Value
  change (ProductNode1532) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1532Value] at hp
  rw [ProductNode1532Value]
  exact product_power (word 225409212 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 225409212 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 225409212 0 0 0 0 0 0 0 225409212 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1537Value
def ProductNode1538 : WideExact := ProductNode1532 ^ 2
theorem ProductNode1538Value : ProductNode1538 = (word 90296234 0 0 0 0 0 0 0) := by
  unfold ProductNode1538
  have hp := ProductNode1537Value
  change (ProductNode1532) ^ 1 = (word 225409212 0 0 0 0 0 0 0) at hp
  rw [ProductNode1532Value] at hp
  rw [ProductNode1532Value]
  exact product_power (word 225409212 0 0 0 0 0 0 0) (word 225409212 0 0 0 0 0 0 0) (word 90296234 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 225409212 0 0 0 0 0 0 0 225409212 0 0 0 0 0 0 0 90296234 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1538Value
def ProductNode1539 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1538
theorem ProductNode1539Value : ProductNode1539 = (word 180592468 0 0 0 0 0 0 0) := by
  unfold ProductNode1539
  rw [ProductNode1538Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 90296234 0 0 0 0 0 0 0 180592468 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1539Value
def ProductNode1540 : WideExact := ProductNode1539 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1540Value : ProductNode1540 = (word 180592467 0 0 0 0 0 0 0) := by
  unfold ProductNode1540
  rw [ProductNode1539Value]
  exact product_sub (word 180592468 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 180592467 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 180592467 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 180592468 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1540Value
def ProductNode1541 : WideExact := ProductNode1540 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1541Value : ProductNode1541 = (word 180592466 0 0 0 0 0 0 0) := by
  unfold ProductNode1541
  rw [ProductNode1540Value]
  exact product_sub (word 180592467 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 180592466 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 180592466 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 180592467 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1541Value
def ProductNode1542 : WideExact := (LiteralOpeningView.eK Final05Point) * ProductNode1541
theorem ProductNode1542Value : ProductNode1542 = (word 1469286587 75550788 622766328 1712809029 0 0 0 0) := by
  unfold ProductNode1542
  rw [show (LiteralOpeningView.eK Final05Point) = (word 639854340 1505613629 721457992 715650501 0 0 0 0) from rfl]
  rw [ProductNode1541Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 180592466 0 0 0 0 0 0 0 1469286587 75550788 622766328 1712809029 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1542Value
def ProductNode1543 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1542
theorem ProductNode1543Value : ProductNode1543 = (word 1469286588 75550788 622766328 1712809029 0 0 0 0) := by
  unfold ProductNode1543
  rw [ProductNode1542Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1469286587 75550788 622766328 1712809029 0 0 0 0 1469286588 75550788 622766328 1712809029 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1543Value
def ProductNode1544 : WideExact := ProductNode1540 ^ 0
theorem ProductNode1544Value : ProductNode1544 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1544
  rw [ProductNode1540Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1544Value
def ProductNode1545 : WideExact := ProductNode1540 ^ 1
theorem ProductNode1545Value : ProductNode1545 = (word 180592467 0 0 0 0 0 0 0) := by
  unfold ProductNode1545
  have hp := ProductNode1544Value
  change (ProductNode1540) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1540Value] at hp
  rw [ProductNode1540Value]
  exact product_power (word 180592467 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 180592467 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 180592467 0 0 0 0 0 0 0 180592467 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1545Value
def ProductNode1546 : WideExact := ProductNode1540 ^ 2
theorem ProductNode1546Value : ProductNode1546 = (word 411168966 0 0 0 0 0 0 0) := by
  unfold ProductNode1546
  have hp := ProductNode1545Value
  change (ProductNode1540) ^ 1 = (word 180592467 0 0 0 0 0 0 0) at hp
  rw [ProductNode1540Value] at hp
  rw [ProductNode1540Value]
  exact product_power (word 180592467 0 0 0 0 0 0 0) (word 180592467 0 0 0 0 0 0 0) (word 411168966 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 180592467 0 0 0 0 0 0 0 180592467 0 0 0 0 0 0 0 411168966 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1546Value
def ProductNode1547 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1546
theorem ProductNode1547Value : ProductNode1547 = (word 822337932 0 0 0 0 0 0 0) := by
  unfold ProductNode1547
  rw [ProductNode1546Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 411168966 0 0 0 0 0 0 0 822337932 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1547Value
def ProductNode1548 : WideExact := ProductNode1547 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1548Value : ProductNode1548 = (word 822337931 0 0 0 0 0 0 0) := by
  unfold ProductNode1548
  rw [ProductNode1547Value]
  exact product_sub (word 822337932 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 822337931 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 822337931 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 822337932 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1548Value
def ProductNode1549 : WideExact := ProductNode1543 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode1549Value : ProductNode1549 = (word 1469286588 75550788 622766328 1712809029 0 0 0 0) := by
  unfold ProductNode1549
  rw [ProductNode1543Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode1549Value
def ProductNode1550 : WideExact := ProductNode1535 * ProductNode1549
theorem ProductNode1550Value : ProductNode1550 = (word 18037068 1517696054 1381216655 1543215551 0 0 0 0) := by
  unfold ProductNode1550
  rw [ProductNode1535Value,ProductNode1549Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1848631799 1335016915 996030444 100450087 0 0 0 0 1469286588 75550788 622766328 1712809029 0 0 0 0 18037068 1517696054 1381216655 1543215551 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1550Value
def ProductNode1551 : WideExact := ProductNode1527 * ProductNode1550
theorem ProductNode1551Value : ProductNode1551 = (word 354940988 498231383 378128715 1963723353 0 0 0 0) := by
  unfold ProductNode1551
  rw [ProductNode1527Value,ProductNode1550Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 590033461 1891122313 1776459350 1819438087 0 0 0 0 18037068 1517696054 1381216655 1543215551 0 0 0 0 354940988 498231383 378128715 1963723353 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1551Value
def ProductNode1552 : WideExact := ProductNode1519 * ProductNode1551
theorem ProductNode1552Value : ProductNode1552 = (word 630073572 384476578 2111818066 156352516 0 0 0 0) := by
  unfold ProductNode1552
  rw [ProductNode1519Value,ProductNode1551Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1433245651 280978576 1923578272 45098320 0 0 0 0 354940988 498231383 378128715 1963723353 0 0 0 0 630073572 384476578 2111818066 156352516 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1552Value
def ProductNode1553 : WideExact := ProductNode1511 * ProductNode1552
theorem ProductNode1553Value : ProductNode1553 = (word 1341976872 892504721 1926698901 235378300 0 0 0 0) := by
  unfold ProductNode1553
  rw [ProductNode1511Value,ProductNode1552Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1216848103 2042154033 234720808 1243759009 0 0 0 0 630073572 384476578 2111818066 156352516 0 0 0 0 1341976872 892504721 1926698901 235378300 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1553Value
def ProductNode1554 : WideExact := ProductNode1503 * ProductNode1553
theorem ProductNode1554Value : ProductNode1554 = (word 1191369668 1184941045 1432617362 1607807838 0 0 0 0) := by
  unfold ProductNode1554
  rw [ProductNode1503Value,ProductNode1553Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1886535525 1194819061 56891591 1252430793 0 0 0 0 1341976872 892504721 1926698901 235378300 0 0 0 0 1191369668 1184941045 1432617362 1607807838 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1554Value
def ProductNode1555 : WideExact := (word 1721215010 0 0 0 0 0 0 0) ^ 0
theorem ProductNode1555Value : ProductNode1555 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1555
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1555Value
def ProductNode1556 : WideExact := (word 1721215010 0 0 0 0 0 0 0) ^ 1
theorem ProductNode1556Value : ProductNode1556 = (word 1721215010 0 0 0 0 0 0 0) := by
  unfold ProductNode1556
  have hp := ProductNode1555Value
  change ((word 1721215010 0 0 0 0 0 0 0)) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 1721215010 0 0 0 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  exact product_power (word 1721215010 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1721215010 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1721215010 0 0 0 0 0 0 0 1721215010 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1556Value
def ProductNode1557 : WideExact := (word 1721215010 0 0 0 0 0 0 0) ^ 2
theorem ProductNode1557Value : ProductNode1557 = (word 818089002 0 0 0 0 0 0 0) := by
  unfold ProductNode1557
  have hp := ProductNode1556Value
  change ((word 1721215010 0 0 0 0 0 0 0)) ^ 1 = (word 1721215010 0 0 0 0 0 0 0) at hp
  change (word 1721215010 0 0 0 0 0 0 0) ^ 1 = (word 1721215010 0 0 0 0 0 0 0) at hp
  exact product_power (word 1721215010 0 0 0 0 0 0 0) (word 1721215010 0 0 0 0 0 0 0) (word 818089002 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1721215010 0 0 0 0 0 0 0 1721215010 0 0 0 0 0 0 0 818089002 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1557Value
def ProductNode1558 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1557
theorem ProductNode1558Value : ProductNode1558 = (word 1636178004 0 0 0 0 0 0 0) := by
  unfold ProductNode1558
  rw [ProductNode1557Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 818089002 0 0 0 0 0 0 0 1636178004 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1558Value
def ProductNode1559 : WideExact := ProductNode1558 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1559Value : ProductNode1559 = (word 1636178003 0 0 0 0 0 0 0) := by
  unfold ProductNode1559
  rw [ProductNode1558Value]
  exact product_sub (word 1636178004 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1636178003 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1636178003 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1636178004 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1559Value
def ProductNode1560 : WideExact := ProductNode1559 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1560Value : ProductNode1560 = (word 1636178002 0 0 0 0 0 0 0) := by
  unfold ProductNode1560
  rw [ProductNode1559Value]
  exact product_sub (word 1636178003 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1636178002 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1636178002 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1636178003 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1560Value
def ProductNode1561 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode1560
theorem ProductNode1561Value : ProductNode1561 = (word 1136200130 2014419736 438802451 1102751722 0 0 0 0) := by
  unfold ProductNode1561
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode1560Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 1636178002 0 0 0 0 0 0 0 1136200130 2014419736 438802451 1102751722 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1561Value
def ProductNode1562 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1561
theorem ProductNode1562Value : ProductNode1562 = (word 1136200131 2014419736 438802451 1102751722 0 0 0 0) := by
  unfold ProductNode1562
  rw [ProductNode1561Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1136200130 2014419736 438802451 1102751722 0 0 0 0 1136200131 2014419736 438802451 1102751722 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1562Value
def ProductNode1563 : WideExact := ProductNode1559 ^ 0
theorem ProductNode1563Value : ProductNode1563 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1563
  rw [ProductNode1559Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1563Value
def ProductNode1564 : WideExact := ProductNode1559 ^ 1
theorem ProductNode1564Value : ProductNode1564 = (word 1636178003 0 0 0 0 0 0 0) := by
  unfold ProductNode1564
  have hp := ProductNode1563Value
  change (ProductNode1559) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1559Value] at hp
  rw [ProductNode1559Value]
  exact product_power (word 1636178003 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1636178003 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1636178003 0 0 0 0 0 0 0 1636178003 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1564Value
def ProductNode1565 : WideExact := ProductNode1559 ^ 2
theorem ProductNode1565Value : ProductNode1565 = (word 696349762 0 0 0 0 0 0 0) := by
  unfold ProductNode1565
  have hp := ProductNode1564Value
  change (ProductNode1559) ^ 1 = (word 1636178003 0 0 0 0 0 0 0) at hp
  rw [ProductNode1559Value] at hp
  rw [ProductNode1559Value]
  exact product_power (word 1636178003 0 0 0 0 0 0 0) (word 1636178003 0 0 0 0 0 0 0) (word 696349762 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1636178003 0 0 0 0 0 0 0 1636178003 0 0 0 0 0 0 0 696349762 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1565Value
def ProductNode1566 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1565
theorem ProductNode1566Value : ProductNode1566 = (word 1392699524 0 0 0 0 0 0 0) := by
  unfold ProductNode1566
  rw [ProductNode1565Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 696349762 0 0 0 0 0 0 0 1392699524 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1566Value
def ProductNode1567 : WideExact := ProductNode1566 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1567Value : ProductNode1567 = (word 1392699523 0 0 0 0 0 0 0) := by
  unfold ProductNode1567
  rw [ProductNode1566Value]
  exact product_sub (word 1392699524 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1392699523 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1392699523 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1392699524 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1567Value
def ProductNode1568 : WideExact := ProductNode1567 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1568Value : ProductNode1568 = (word 1392699522 0 0 0 0 0 0 0) := by
  unfold ProductNode1568
  rw [ProductNode1567Value]
  exact product_sub (word 1392699523 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1392699522 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1392699522 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1392699523 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1568Value
def ProductNode1569 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode1568
theorem ProductNode1569Value : ProductNode1569 = (word 207685646 2134790689 1805263968 537494105 0 0 0 0) := by
  unfold ProductNode1569
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode1568Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 1392699522 0 0 0 0 0 0 0 207685646 2134790689 1805263968 537494105 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1569Value
def ProductNode1570 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1569
theorem ProductNode1570Value : ProductNode1570 = (word 207685647 2134790689 1805263968 537494105 0 0 0 0) := by
  unfold ProductNode1570
  rw [ProductNode1569Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 207685646 2134790689 1805263968 537494105 0 0 0 0 207685647 2134790689 1805263968 537494105 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1570Value
def ProductNode1571 : WideExact := ProductNode1567 ^ 0
theorem ProductNode1571Value : ProductNode1571 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1571
  rw [ProductNode1567Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1571Value
def ProductNode1572 : WideExact := ProductNode1567 ^ 1
theorem ProductNode1572Value : ProductNode1572 = (word 1392699523 0 0 0 0 0 0 0) := by
  unfold ProductNode1572
  have hp := ProductNode1571Value
  change (ProductNode1567) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1567Value] at hp
  rw [ProductNode1567Value]
  exact product_power (word 1392699523 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1392699523 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1392699523 0 0 0 0 0 0 0 1392699523 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1572Value
def ProductNode1573 : WideExact := ProductNode1567 ^ 2
theorem ProductNode1573Value : ProductNode1573 = (word 487553188 0 0 0 0 0 0 0) := by
  unfold ProductNode1573
  have hp := ProductNode1572Value
  change (ProductNode1567) ^ 1 = (word 1392699523 0 0 0 0 0 0 0) at hp
  rw [ProductNode1567Value] at hp
  rw [ProductNode1567Value]
  exact product_power (word 1392699523 0 0 0 0 0 0 0) (word 1392699523 0 0 0 0 0 0 0) (word 487553188 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1392699523 0 0 0 0 0 0 0 1392699523 0 0 0 0 0 0 0 487553188 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1573Value
def ProductNode1574 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1573
theorem ProductNode1574Value : ProductNode1574 = (word 975106376 0 0 0 0 0 0 0) := by
  unfold ProductNode1574
  rw [ProductNode1573Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 487553188 0 0 0 0 0 0 0 975106376 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1574Value
end AspisRefine.PinnedArithmetic
