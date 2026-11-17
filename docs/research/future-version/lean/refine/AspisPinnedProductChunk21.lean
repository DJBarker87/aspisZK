import AspisPinnedProductChunk20
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1
attribute [local irreducible] word
def ProductNode1575 : WideExact := ProductNode1571 ^ 0
theorem ProductNode1575Value : ProductNode1575 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1575
  rw [ProductNode1571Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1575Value
def ProductNode1576 : WideExact := ProductNode1571 ^ 1
theorem ProductNode1576Value : ProductNode1576 = (word 1636178003 0 0 0 0 0 0 0) := by
  unfold ProductNode1576
  have hp := ProductNode1575Value
  change (ProductNode1571) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1571Value] at hp
  rw [ProductNode1571Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1636178003 0 0 0 0 0 0 0 1636178003 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1576Value
def ProductNode1577 : WideExact := ProductNode1571 ^ 2
theorem ProductNode1577Value : ProductNode1577 = (word 696349762 0 0 0 0 0 0 0) := by
  unfold ProductNode1577
  have hp := ProductNode1576Value
  change (ProductNode1571) ^ 1 = (word 1636178003 0 0 0 0 0 0 0) at hp
  rw [ProductNode1571Value] at hp
  rw [ProductNode1571Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1636178003 0 0 0 0 0 0 0 1636178003 0 0 0 0 0 0 0 696349762 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1577Value
def ProductNode1578 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1577
theorem ProductNode1578Value : ProductNode1578 = (word 1392699524 0 0 0 0 0 0 0) := by
  unfold ProductNode1578
  rw [ProductNode1577Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 696349762 0 0 0 0 0 0 0 1392699524 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1578Value
def ProductNode1579 : WideExact := ProductNode1578 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1579Value : ProductNode1579 = (word 1392699523 0 0 0 0 0 0 0) := by
  unfold ProductNode1579
  rw [ProductNode1578Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1392699523 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1392699524 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1579Value
def ProductNode1580 : WideExact := ProductNode1579 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1580Value : ProductNode1580 = (word 1392699522 0 0 0 0 0 0 0) := by
  unfold ProductNode1580
  rw [ProductNode1579Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1392699522 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1392699523 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1580Value
def ProductNode1581 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode1580
theorem ProductNode1581Value : ProductNode1581 = (word 207685646 2134790689 1805263968 537494105 0 0 0 0) := by
  unfold ProductNode1581
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode1580Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 1392699522 0 0 0 0 0 0 0 207685646 2134790689 1805263968 537494105 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1581Value
def ProductNode1582 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1581
theorem ProductNode1582Value : ProductNode1582 = (word 207685647 2134790689 1805263968 537494105 0 0 0 0) := by
  unfold ProductNode1582
  rw [ProductNode1581Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 207685646 2134790689 1805263968 537494105 0 0 0 0 207685647 2134790689 1805263968 537494105 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1582Value
def ProductNode1583 : WideExact := ProductNode1579 ^ 0
theorem ProductNode1583Value : ProductNode1583 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1583
  rw [ProductNode1579Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1583Value
def ProductNode1584 : WideExact := ProductNode1579 ^ 1
theorem ProductNode1584Value : ProductNode1584 = (word 1392699523 0 0 0 0 0 0 0) := by
  unfold ProductNode1584
  have hp := ProductNode1583Value
  change (ProductNode1579) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1579Value] at hp
  rw [ProductNode1579Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1392699523 0 0 0 0 0 0 0 1392699523 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1584Value
def ProductNode1585 : WideExact := ProductNode1579 ^ 2
theorem ProductNode1585Value : ProductNode1585 = (word 487553188 0 0 0 0 0 0 0) := by
  unfold ProductNode1585
  have hp := ProductNode1584Value
  change (ProductNode1579) ^ 1 = (word 1392699523 0 0 0 0 0 0 0) at hp
  rw [ProductNode1579Value] at hp
  rw [ProductNode1579Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1392699523 0 0 0 0 0 0 0 1392699523 0 0 0 0 0 0 0 487553188 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1585Value
def ProductNode1586 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1585
theorem ProductNode1586Value : ProductNode1586 = (word 975106376 0 0 0 0 0 0 0) := by
  unfold ProductNode1586
  rw [ProductNode1585Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 487553188 0 0 0 0 0 0 0 975106376 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1586Value
def ProductNode1587 : WideExact := ProductNode1586 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1587Value : ProductNode1587 = (word 975106375 0 0 0 0 0 0 0) := by
  unfold ProductNode1587
  rw [ProductNode1586Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 975106375 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 975106376 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1587Value
def ProductNode1588 : WideExact := ProductNode1587 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1588Value : ProductNode1588 = (word 975106374 0 0 0 0 0 0 0) := by
  unfold ProductNode1588
  rw [ProductNode1587Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 975106374 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 975106375 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1588Value
def ProductNode1589 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode1588
theorem ProductNode1589Value : ProductNode1589 = (word 1255557175 560798814 1864085187 1696920179 0 0 0 0) := by
  unfold ProductNode1589
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode1588Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 975106374 0 0 0 0 0 0 0 1255557175 560798814 1864085187 1696920179 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1589Value
def ProductNode1590 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1589
theorem ProductNode1590Value : ProductNode1590 = (word 1255557176 560798814 1864085187 1696920179 0 0 0 0) := by
  unfold ProductNode1590
  rw [ProductNode1589Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1255557175 560798814 1864085187 1696920179 0 0 0 0 1255557176 560798814 1864085187 1696920179 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1590Value
def ProductNode1591 : WideExact := ProductNode1587 ^ 0
theorem ProductNode1591Value : ProductNode1591 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1591
  rw [ProductNode1587Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1591Value
def ProductNode1592 : WideExact := ProductNode1587 ^ 1
theorem ProductNode1592Value : ProductNode1592 = (word 975106375 0 0 0 0 0 0 0) := by
  unfold ProductNode1592
  have hp := ProductNode1591Value
  change (ProductNode1587) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1587Value] at hp
  rw [ProductNode1587Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 975106375 0 0 0 0 0 0 0 975106375 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1592Value
def ProductNode1593 : WideExact := ProductNode1587 ^ 2
theorem ProductNode1593Value : ProductNode1593 = (word 913232852 0 0 0 0 0 0 0) := by
  unfold ProductNode1593
  have hp := ProductNode1592Value
  change (ProductNode1587) ^ 1 = (word 975106375 0 0 0 0 0 0 0) at hp
  rw [ProductNode1587Value] at hp
  rw [ProductNode1587Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 975106375 0 0 0 0 0 0 0 975106375 0 0 0 0 0 0 0 913232852 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1593Value
def ProductNode1594 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1593
theorem ProductNode1594Value : ProductNode1594 = (word 1826465704 0 0 0 0 0 0 0) := by
  unfold ProductNode1594
  rw [ProductNode1593Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 913232852 0 0 0 0 0 0 0 1826465704 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1594Value
def ProductNode1595 : WideExact := ProductNode1594 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1595Value : ProductNode1595 = (word 1826465703 0 0 0 0 0 0 0) := by
  unfold ProductNode1595
  rw [ProductNode1594Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1826465703 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1826465704 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1595Value
def ProductNode1596 : WideExact := ProductNode1595 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1596Value : ProductNode1596 = (word 1826465702 0 0 0 0 0 0 0) := by
  unfold ProductNode1596
  rw [ProductNode1595Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1826465702 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1826465703 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1596Value
def ProductNode1597 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode1596
theorem ProductNode1597Value : ProductNode1597 = (word 1997937980 466421196 1051369388 578468185 0 0 0 0) := by
  unfold ProductNode1597
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode1596Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 1826465702 0 0 0 0 0 0 0 1997937980 466421196 1051369388 578468185 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1597Value
def ProductNode1598 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1597
theorem ProductNode1598Value : ProductNode1598 = (word 1997937981 466421196 1051369388 578468185 0 0 0 0) := by
  unfold ProductNode1598
  rw [ProductNode1597Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1997937980 466421196 1051369388 578468185 0 0 0 0 1997937981 466421196 1051369388 578468185 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1598Value
def ProductNode1599 : WideExact := ProductNode1595 ^ 0
theorem ProductNode1599Value : ProductNode1599 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1599
  rw [ProductNode1595Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1599Value
def ProductNode1600 : WideExact := ProductNode1595 ^ 1
theorem ProductNode1600Value : ProductNode1600 = (word 1826465703 0 0 0 0 0 0 0) := by
  unfold ProductNode1600
  have hp := ProductNode1599Value
  change (ProductNode1595) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1595Value] at hp
  rw [ProductNode1595Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1826465703 0 0 0 0 0 0 0 1826465703 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1600Value
def ProductNode1601 : WideExact := ProductNode1595 ^ 2
theorem ProductNode1601Value : ProductNode1601 = (word 683202993 0 0 0 0 0 0 0) := by
  unfold ProductNode1601
  have hp := ProductNode1600Value
  change (ProductNode1595) ^ 1 = (word 1826465703 0 0 0 0 0 0 0) at hp
  rw [ProductNode1595Value] at hp
  rw [ProductNode1595Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1826465703 0 0 0 0 0 0 0 1826465703 0 0 0 0 0 0 0 683202993 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1601Value
def ProductNode1602 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1601
theorem ProductNode1602Value : ProductNode1602 = (word 1366405986 0 0 0 0 0 0 0) := by
  unfold ProductNode1602
  rw [ProductNode1601Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 683202993 0 0 0 0 0 0 0 1366405986 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1602Value
def ProductNode1603 : WideExact := ProductNode1602 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1603Value : ProductNode1603 = (word 1366405985 0 0 0 0 0 0 0) := by
  unfold ProductNode1603
  rw [ProductNode1602Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1366405985 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1366405986 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1603Value
def ProductNode1604 : WideExact := ProductNode1603 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1604Value : ProductNode1604 = (word 1366405984 0 0 0 0 0 0 0) := by
  unfold ProductNode1604
  rw [ProductNode1603Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1366405984 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1366405985 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1604Value
def ProductNode1605 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode1604
theorem ProductNode1605Value : ProductNode1605 = (word 750575593 1915740430 2094581161 1196721642 0 0 0 0) := by
  unfold ProductNode1605
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode1604Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 1366405984 0 0 0 0 0 0 0 750575593 1915740430 2094581161 1196721642 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1605Value
def ProductNode1606 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1605
theorem ProductNode1606Value : ProductNode1606 = (word 750575594 1915740430 2094581161 1196721642 0 0 0 0) := by
  unfold ProductNode1606
  rw [ProductNode1605Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 750575593 1915740430 2094581161 1196721642 0 0 0 0 750575594 1915740430 2094581161 1196721642 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1606Value
def ProductNode1607 : WideExact := ProductNode1603 ^ 0
theorem ProductNode1607Value : ProductNode1607 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1607
  rw [ProductNode1603Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1607Value
def ProductNode1608 : WideExact := ProductNode1603 ^ 1
theorem ProductNode1608Value : ProductNode1608 = (word 1366405985 0 0 0 0 0 0 0) := by
  unfold ProductNode1608
  have hp := ProductNode1607Value
  change (ProductNode1603) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1603Value] at hp
  rw [ProductNode1603Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1366405985 0 0 0 0 0 0 0 1366405985 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1608Value
def ProductNode1609 : WideExact := ProductNode1603 ^ 2
theorem ProductNode1609Value : ProductNode1609 = (word 1864701639 0 0 0 0 0 0 0) := by
  unfold ProductNode1609
  have hp := ProductNode1608Value
  change (ProductNode1603) ^ 1 = (word 1366405985 0 0 0 0 0 0 0) at hp
  rw [ProductNode1603Value] at hp
  rw [ProductNode1603Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1366405985 0 0 0 0 0 0 0 1366405985 0 0 0 0 0 0 0 1864701639 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1609Value
def ProductNode1610 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1609
theorem ProductNode1610Value : ProductNode1610 = (word 1581919631 0 0 0 0 0 0 0) := by
  unfold ProductNode1610
  rw [ProductNode1609Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1864701639 0 0 0 0 0 0 0 1581919631 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1610Value
def ProductNode1611 : WideExact := ProductNode1610 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1611Value : ProductNode1611 = (word 1581919630 0 0 0 0 0 0 0) := by
  unfold ProductNode1611
  rw [ProductNode1610Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1581919630 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1581919631 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1611Value
def ProductNode1612 : WideExact := ProductNode1611 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1612Value : ProductNode1612 = (word 1581919629 0 0 0 0 0 0 0) := by
  unfold ProductNode1612
  rw [ProductNode1611Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1581919629 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1581919630 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1612Value
def ProductNode1613 : WideExact := (LiteralOpeningView.eK Final05Point) * ProductNode1612
theorem ProductNode1613Value : ProductNode1613 = (word 366709477 740471130 1806835315 85200710 0 0 0 0) := by
  unfold ProductNode1613
  rw [show (LiteralOpeningView.eK Final05Point) = (word 639854340 1505613629 721457992 715650501 0 0 0 0) from rfl]
  rw [ProductNode1612Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 1581919629 0 0 0 0 0 0 0 366709477 740471130 1806835315 85200710 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1613Value
def ProductNode1614 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1613
theorem ProductNode1614Value : ProductNode1614 = (word 366709478 740471130 1806835315 85200710 0 0 0 0) := by
  unfold ProductNode1614
  rw [ProductNode1613Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 366709477 740471130 1806835315 85200710 0 0 0 0 366709478 740471130 1806835315 85200710 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1614Value
def ProductNode1615 : WideExact := ProductNode1611 ^ 0
theorem ProductNode1615Value : ProductNode1615 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1615
  rw [ProductNode1611Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1615Value
def ProductNode1616 : WideExact := ProductNode1611 ^ 1
theorem ProductNode1616Value : ProductNode1616 = (word 1581919630 0 0 0 0 0 0 0) := by
  unfold ProductNode1616
  have hp := ProductNode1615Value
  change (ProductNode1611) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1611Value] at hp
  rw [ProductNode1611Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1581919630 0 0 0 0 0 0 0 1581919630 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1616Value
def ProductNode1617 : WideExact := ProductNode1611 ^ 2
theorem ProductNode1617Value : ProductNode1617 = (word 1806194857 0 0 0 0 0 0 0) := by
  unfold ProductNode1617
  have hp := ProductNode1616Value
  change (ProductNode1611) ^ 1 = (word 1581919630 0 0 0 0 0 0 0) at hp
  rw [ProductNode1611Value] at hp
  rw [ProductNode1611Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1581919630 0 0 0 0 0 0 0 1581919630 0 0 0 0 0 0 0 1806194857 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1617Value
def ProductNode1618 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1617
theorem ProductNode1618Value : ProductNode1618 = (word 1464906067 0 0 0 0 0 0 0) := by
  unfold ProductNode1618
  rw [ProductNode1617Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1806194857 0 0 0 0 0 0 0 1464906067 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1618Value
def ProductNode1619 : WideExact := ProductNode1618 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1619Value : ProductNode1619 = (word 1464906066 0 0 0 0 0 0 0) := by
  unfold ProductNode1619
  rw [ProductNode1618Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1464906066 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1464906067 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1619Value
def ProductNode1620 : WideExact := ProductNode1614 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode1620Value : ProductNode1620 = (word 366709478 740471130 1806835315 85200710 0 0 0 0) := by
  unfold ProductNode1620
  rw [ProductNode1614Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode1620Value
def ProductNode1621 : WideExact := ProductNode1606 * ProductNode1620
theorem ProductNode1621Value : ProductNode1621 = (word 1395838442 1532408225 1774200808 744314853 0 0 0 0) := by
  unfold ProductNode1621
  rw [ProductNode1606Value,ProductNode1620Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 750575594 1915740430 2094581161 1196721642 0 0 0 0 366709478 740471130 1806835315 85200710 0 0 0 0 1395838442 1532408225 1774200808 744314853 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1621Value
def ProductNode1622 : WideExact := ProductNode1598 * ProductNode1621
theorem ProductNode1622Value : ProductNode1622 = (word 1848668472 198007049 1557458741 510107271 0 0 0 0) := by
  unfold ProductNode1622
  rw [ProductNode1598Value,ProductNode1621Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1997937981 466421196 1051369388 578468185 0 0 0 0 1395838442 1532408225 1774200808 744314853 0 0 0 0 1848668472 198007049 1557458741 510107271 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1622Value
def ProductNode1623 : WideExact := ProductNode1590 * ProductNode1622
theorem ProductNode1623Value : ProductNode1623 = (word 315436589 1887490755 805852657 434536687 0 0 0 0) := by
  unfold ProductNode1623
  rw [ProductNode1590Value,ProductNode1622Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1255557176 560798814 1864085187 1696920179 0 0 0 0 1848668472 198007049 1557458741 510107271 0 0 0 0 315436589 1887490755 805852657 434536687 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1623Value
def ProductNode1624 : WideExact := ProductNode1582 * ProductNode1623
theorem ProductNode1624Value : ProductNode1624 = (word 1764032746 1092261547 66729749 724986785 0 0 0 0) := by
  unfold ProductNode1624
  rw [ProductNode1582Value,ProductNode1623Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 207685647 2134790689 1805263968 537494105 0 0 0 0 315436589 1887490755 805852657 434536687 0 0 0 0 1764032746 1092261547 66729749 724986785 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1624Value
def ProductNode1625 : WideExact := ProductNode1574 * ProductNode1624
theorem ProductNode1625Value : ProductNode1625 = (word 1424290318 1986731051 1081686035 1066955875 0 0 0 0) := by
  unfold ProductNode1625
  rw [ProductNode1574Value,ProductNode1624Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1136200131 2014419736 438802451 1102751722 0 0 0 0 1764032746 1092261547 66729749 724986785 0 0 0 0 1424290318 1986731051 1081686035 1066955875 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1625Value
def ProductNode1626 : WideExact := (word 1084303324 0 0 0 0 0 0 0) ^ 0
theorem ProductNode1626Value : ProductNode1626 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1626
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1626Value
def ProductNode1627 : WideExact := (word 1084303324 0 0 0 0 0 0 0) ^ 1
theorem ProductNode1627Value : ProductNode1627 = (word 1084303324 0 0 0 0 0 0 0) := by
  unfold ProductNode1627
  have hp := ProductNode1626Value
  change ((word 1084303324 0 0 0 0 0 0 0)) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 1084303324 0 0 0 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1084303324 0 0 0 0 0 0 0 1084303324 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1627Value
def ProductNode1628 : WideExact := (word 1084303324 0 0 0 0 0 0 0) ^ 2
theorem ProductNode1628Value : ProductNode1628 = (word 1234089938 0 0 0 0 0 0 0) := by
  unfold ProductNode1628
  have hp := ProductNode1627Value
  change ((word 1084303324 0 0 0 0 0 0 0)) ^ 1 = (word 1084303324 0 0 0 0 0 0 0) at hp
  change (word 1084303324 0 0 0 0 0 0 0) ^ 1 = (word 1084303324 0 0 0 0 0 0 0) at hp
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1084303324 0 0 0 0 0 0 0 1084303324 0 0 0 0 0 0 0 1234089938 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1628Value
def ProductNode1629 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1628
theorem ProductNode1629Value : ProductNode1629 = (word 320696229 0 0 0 0 0 0 0) := by
  unfold ProductNode1629
  rw [ProductNode1628Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1234089938 0 0 0 0 0 0 0 320696229 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1629Value
def ProductNode1630 : WideExact := ProductNode1629 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1630Value : ProductNode1630 = (word 320696228 0 0 0 0 0 0 0) := by
  unfold ProductNode1630
  rw [ProductNode1629Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 320696228 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 320696229 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1630Value
def ProductNode1631 : WideExact := ProductNode1630 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1631Value : ProductNode1631 = (word 320696227 0 0 0 0 0 0 0) := by
  unfold ProductNode1631
  rw [ProductNode1630Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 320696227 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 320696228 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1631Value
def ProductNode1632 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode1631
theorem ProductNode1632Value : ProductNode1632 = (word 1928627488 116507144 201686800 853066014 0 0 0 0) := by
  unfold ProductNode1632
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode1631Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 320696227 0 0 0 0 0 0 0 1928627488 116507144 201686800 853066014 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1632Value
def ProductNode1633 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1632
theorem ProductNode1633Value : ProductNode1633 = (word 1928627489 116507144 201686800 853066014 0 0 0 0) := by
  unfold ProductNode1633
  rw [ProductNode1632Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1928627488 116507144 201686800 853066014 0 0 0 0 1928627489 116507144 201686800 853066014 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1633Value
def ProductNode1634 : WideExact := ProductNode1630 ^ 0
theorem ProductNode1634Value : ProductNode1634 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1634
  rw [ProductNode1630Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1634Value
def ProductNode1635 : WideExact := ProductNode1630 ^ 1
theorem ProductNode1635Value : ProductNode1635 = (word 320696228 0 0 0 0 0 0 0) := by
  unfold ProductNode1635
  have hp := ProductNode1634Value
  change (ProductNode1630) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1630Value] at hp
  rw [ProductNode1630Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 320696228 0 0 0 0 0 0 0 320696228 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1635Value
def ProductNode1636 : WideExact := ProductNode1630 ^ 2
theorem ProductNode1636Value : ProductNode1636 = (word 1454531833 0 0 0 0 0 0 0) := by
  unfold ProductNode1636
  have hp := ProductNode1635Value
  change (ProductNode1630) ^ 1 = (word 320696228 0 0 0 0 0 0 0) at hp
  rw [ProductNode1630Value] at hp
  rw [ProductNode1630Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 320696228 0 0 0 0 0 0 0 320696228 0 0 0 0 0 0 0 1454531833 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1636Value
def ProductNode1637 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1636
theorem ProductNode1637Value : ProductNode1637 = (word 761580019 0 0 0 0 0 0 0) := by
  unfold ProductNode1637
  rw [ProductNode1636Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1454531833 0 0 0 0 0 0 0 761580019 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1637Value
def ProductNode1638 : WideExact := ProductNode1637 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1638Value : ProductNode1638 = (word 761580018 0 0 0 0 0 0 0) := by
  unfold ProductNode1638
  rw [ProductNode1637Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 761580018 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 761580019 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1638Value
def ProductNode1639 : WideExact := ProductNode1638 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1639Value : ProductNode1639 = (word 761580017 0 0 0 0 0 0 0) := by
  unfold ProductNode1639
  rw [ProductNode1638Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 761580017 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 761580018 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1639Value
def ProductNode1640 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode1639
theorem ProductNode1640Value : ProductNode1640 = (word 2102408844 1024283532 1313128506 127713358 0 0 0 0) := by
  unfold ProductNode1640
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode1639Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 761580017 0 0 0 0 0 0 0 2102408844 1024283532 1313128506 127713358 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1640Value
def ProductNode1641 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1640
theorem ProductNode1641Value : ProductNode1641 = (word 2102408845 1024283532 1313128506 127713358 0 0 0 0) := by
  unfold ProductNode1641
  rw [ProductNode1640Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2102408844 1024283532 1313128506 127713358 0 0 0 0 2102408845 1024283532 1313128506 127713358 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1641Value
def ProductNode1642 : WideExact := ProductNode1638 ^ 0
theorem ProductNode1642Value : ProductNode1642 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1642
  rw [ProductNode1638Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1642Value
def ProductNode1643 : WideExact := ProductNode1638 ^ 1
theorem ProductNode1643Value : ProductNode1643 = (word 761580018 0 0 0 0 0 0 0) := by
  unfold ProductNode1643
  have hp := ProductNode1642Value
  change (ProductNode1638) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1638Value] at hp
  rw [ProductNode1638Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 761580018 0 0 0 0 0 0 0 761580018 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1643Value
def ProductNode1644 : WideExact := ProductNode1638 ^ 2
theorem ProductNode1644Value : ProductNode1644 = (word 142022175 0 0 0 0 0 0 0) := by
  unfold ProductNode1644
  have hp := ProductNode1643Value
  change (ProductNode1638) ^ 1 = (word 761580018 0 0 0 0 0 0 0) at hp
  rw [ProductNode1638Value] at hp
  rw [ProductNode1638Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 761580018 0 0 0 0 0 0 0 761580018 0 0 0 0 0 0 0 142022175 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1644Value
def ProductNode1645 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1644
theorem ProductNode1645Value : ProductNode1645 = (word 284044350 0 0 0 0 0 0 0) := by
  unfold ProductNode1645
  rw [ProductNode1644Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 142022175 0 0 0 0 0 0 0 284044350 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1645Value
def ProductNode1646 : WideExact := ProductNode1645 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1646Value : ProductNode1646 = (word 284044349 0 0 0 0 0 0 0) := by
  unfold ProductNode1646
  rw [ProductNode1645Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 284044349 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 284044350 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1646Value
def ProductNode1647 : WideExact := ProductNode1646 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1647Value : ProductNode1647 = (word 284044348 0 0 0 0 0 0 0) := by
  unfold ProductNode1647
  rw [ProductNode1646Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 284044348 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 284044349 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1647Value
def ProductNode1648 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode1647
theorem ProductNode1648Value : ProductNode1648 = (word 716833971 1435634888 1273081092 1260939012 0 0 0 0) := by
  unfold ProductNode1648
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode1647Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 284044348 0 0 0 0 0 0 0 716833971 1435634888 1273081092 1260939012 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1648Value
def ProductNode1649 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1648
theorem ProductNode1649Value : ProductNode1649 = (word 716833972 1435634888 1273081092 1260939012 0 0 0 0) := by
  unfold ProductNode1649
  rw [ProductNode1648Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 716833971 1435634888 1273081092 1260939012 0 0 0 0 716833972 1435634888 1273081092 1260939012 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1649Value
end AspisRefine.PinnedArithmetic
