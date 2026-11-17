import AspisPinnedProductChunk21
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1
attribute [local irreducible] word
def ProductNode1650 : WideExact := ProductNode1646 ^ 0
theorem ProductNode1650Value : ProductNode1650 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1650
  rw [ProductNode1646Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1650Value
def ProductNode1651 : WideExact := ProductNode1646 ^ 1
theorem ProductNode1651Value : ProductNode1651 = (word 284044349 0 0 0 0 0 0 0) := by
  unfold ProductNode1651
  have hp := ProductNode1650Value
  change (ProductNode1646) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1646Value] at hp
  rw [ProductNode1646Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 284044349 0 0 0 0 0 0 0 284044349 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1651Value
def ProductNode1652 : WideExact := ProductNode1646 ^ 2
theorem ProductNode1652Value : ProductNode1652 = (word 1800293572 0 0 0 0 0 0 0) := by
  unfold ProductNode1652
  have hp := ProductNode1651Value
  change (ProductNode1646) ^ 1 = (word 284044349 0 0 0 0 0 0 0) at hp
  rw [ProductNode1646Value] at hp
  rw [ProductNode1646Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 284044349 0 0 0 0 0 0 0 284044349 0 0 0 0 0 0 0 1800293572 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1652Value
def ProductNode1653 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1652
theorem ProductNode1653Value : ProductNode1653 = (word 1453103497 0 0 0 0 0 0 0) := by
  unfold ProductNode1653
  rw [ProductNode1652Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1800293572 0 0 0 0 0 0 0 1453103497 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1653Value
def ProductNode1654 : WideExact := ProductNode1653 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1654Value : ProductNode1654 = (word 1453103496 0 0 0 0 0 0 0) := by
  unfold ProductNode1654
  rw [ProductNode1653Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1453103496 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1453103497 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1654Value
def ProductNode1655 : WideExact := ProductNode1654 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1655Value : ProductNode1655 = (word 1453103495 0 0 0 0 0 0 0) := by
  unfold ProductNode1655
  rw [ProductNode1654Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1453103495 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1453103496 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1655Value
def ProductNode1656 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode1655
theorem ProductNode1656Value : ProductNode1656 = (word 307395604 40801456 1154134494 1488237389 0 0 0 0) := by
  unfold ProductNode1656
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode1655Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 1453103495 0 0 0 0 0 0 0 307395604 40801456 1154134494 1488237389 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1656Value
def ProductNode1657 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1656
theorem ProductNode1657Value : ProductNode1657 = (word 307395605 40801456 1154134494 1488237389 0 0 0 0) := by
  unfold ProductNode1657
  rw [ProductNode1656Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 307395604 40801456 1154134494 1488237389 0 0 0 0 307395605 40801456 1154134494 1488237389 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1657Value
def ProductNode1658 : WideExact := ProductNode1654 ^ 0
theorem ProductNode1658Value : ProductNode1658 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1658
  rw [ProductNode1654Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1658Value
def ProductNode1659 : WideExact := ProductNode1654 ^ 1
theorem ProductNode1659Value : ProductNode1659 = (word 1453103496 0 0 0 0 0 0 0) := by
  unfold ProductNode1659
  have hp := ProductNode1658Value
  change (ProductNode1654) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1654Value] at hp
  rw [ProductNode1654Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1453103496 0 0 0 0 0 0 0 1453103496 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1659Value
def ProductNode1660 : WideExact := ProductNode1654 ^ 2
theorem ProductNode1660Value : ProductNode1660 = (word 342820390 0 0 0 0 0 0 0) := by
  unfold ProductNode1660
  have hp := ProductNode1659Value
  change (ProductNode1654) ^ 1 = (word 1453103496 0 0 0 0 0 0 0) at hp
  rw [ProductNode1654Value] at hp
  rw [ProductNode1654Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1453103496 0 0 0 0 0 0 0 1453103496 0 0 0 0 0 0 0 342820390 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1660Value
def ProductNode1661 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1660
theorem ProductNode1661Value : ProductNode1661 = (word 685640780 0 0 0 0 0 0 0) := by
  unfold ProductNode1661
  rw [ProductNode1660Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 342820390 0 0 0 0 0 0 0 685640780 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1661Value
def ProductNode1662 : WideExact := ProductNode1661 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1662Value : ProductNode1662 = (word 685640779 0 0 0 0 0 0 0) := by
  unfold ProductNode1662
  rw [ProductNode1661Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 685640779 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 685640780 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1662Value
def ProductNode1663 : WideExact := ProductNode1662 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1663Value : ProductNode1663 = (word 685640778 0 0 0 0 0 0 0) := by
  unfold ProductNode1663
  rw [ProductNode1662Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 685640778 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 685640779 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1663Value
def ProductNode1664 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode1663
theorem ProductNode1664Value : ProductNode1664 = (word 581716050 472921256 1979758595 1693301669 0 0 0 0) := by
  unfold ProductNode1664
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode1663Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 685640778 0 0 0 0 0 0 0 581716050 472921256 1979758595 1693301669 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1664Value
def ProductNode1665 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1664
theorem ProductNode1665Value : ProductNode1665 = (word 581716051 472921256 1979758595 1693301669 0 0 0 0) := by
  unfold ProductNode1665
  rw [ProductNode1664Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 581716050 472921256 1979758595 1693301669 0 0 0 0 581716051 472921256 1979758595 1693301669 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1665Value
def ProductNode1666 : WideExact := ProductNode1662 ^ 0
theorem ProductNode1666Value : ProductNode1666 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1666
  rw [ProductNode1662Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1666Value
def ProductNode1667 : WideExact := ProductNode1662 ^ 1
theorem ProductNode1667Value : ProductNode1667 = (word 685640779 0 0 0 0 0 0 0) := by
  unfold ProductNode1667
  have hp := ProductNode1666Value
  change (ProductNode1662) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1662Value] at hp
  rw [ProductNode1662Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 685640779 0 0 0 0 0 0 0 685640779 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1667Value
def ProductNode1668 : WideExact := ProductNode1662 ^ 2
theorem ProductNode1668Value : ProductNode1668 = (word 1337419482 0 0 0 0 0 0 0) := by
  unfold ProductNode1668
  have hp := ProductNode1667Value
  change (ProductNode1662) ^ 1 = (word 685640779 0 0 0 0 0 0 0) at hp
  rw [ProductNode1662Value] at hp
  rw [ProductNode1662Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 685640779 0 0 0 0 0 0 0 685640779 0 0 0 0 0 0 0 1337419482 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1668Value
def ProductNode1669 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1668
theorem ProductNode1669Value : ProductNode1669 = (word 527355317 0 0 0 0 0 0 0) := by
  unfold ProductNode1669
  rw [ProductNode1668Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1337419482 0 0 0 0 0 0 0 527355317 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1669Value
def ProductNode1670 : WideExact := ProductNode1669 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1670Value : ProductNode1670 = (word 527355316 0 0 0 0 0 0 0) := by
  unfold ProductNode1670
  rw [ProductNode1669Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 527355316 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 527355317 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1670Value
def ProductNode1671 : WideExact := ProductNode1670 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1671Value : ProductNode1671 = (word 527355315 0 0 0 0 0 0 0) := by
  unfold ProductNode1671
  rw [ProductNode1670Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 527355315 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 527355316 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1671Value
def ProductNode1672 : WideExact := (LiteralOpeningView.eK Final05Point) * ProductNode1671
theorem ProductNode1672Value : ProductNode1672 = (word 1297404533 978911780 316080285 1398748200 0 0 0 0) := by
  unfold ProductNode1672
  rw [show (LiteralOpeningView.eK Final05Point) = (word 639854340 1505613629 721457992 715650501 0 0 0 0) from rfl]
  rw [ProductNode1671Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 527355315 0 0 0 0 0 0 0 1297404533 978911780 316080285 1398748200 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1672Value
def ProductNode1673 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1672
theorem ProductNode1673Value : ProductNode1673 = (word 1297404534 978911780 316080285 1398748200 0 0 0 0) := by
  unfold ProductNode1673
  rw [ProductNode1672Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1297404533 978911780 316080285 1398748200 0 0 0 0 1297404534 978911780 316080285 1398748200 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1673Value
def ProductNode1674 : WideExact := ProductNode1670 ^ 0
theorem ProductNode1674Value : ProductNode1674 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1674
  rw [ProductNode1670Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1674Value
def ProductNode1675 : WideExact := ProductNode1670 ^ 1
theorem ProductNode1675Value : ProductNode1675 = (word 527355316 0 0 0 0 0 0 0) := by
  unfold ProductNode1675
  have hp := ProductNode1674Value
  change (ProductNode1670) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1670Value] at hp
  rw [ProductNode1670Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 527355316 0 0 0 0 0 0 0 527355316 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1675Value
def ProductNode1676 : WideExact := ProductNode1670 ^ 2
theorem ProductNode1676Value : ProductNode1676 = (word 196203038 0 0 0 0 0 0 0) := by
  unfold ProductNode1676
  have hp := ProductNode1675Value
  change (ProductNode1670) ^ 1 = (word 527355316 0 0 0 0 0 0 0) at hp
  rw [ProductNode1670Value] at hp
  rw [ProductNode1670Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 527355316 0 0 0 0 0 0 0 527355316 0 0 0 0 0 0 0 196203038 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1676Value
def ProductNode1677 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1676
theorem ProductNode1677Value : ProductNode1677 = (word 392406076 0 0 0 0 0 0 0) := by
  unfold ProductNode1677
  rw [ProductNode1676Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 196203038 0 0 0 0 0 0 0 392406076 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1677Value
def ProductNode1678 : WideExact := ProductNode1677 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1678Value : ProductNode1678 = (word 392406075 0 0 0 0 0 0 0) := by
  unfold ProductNode1678
  rw [ProductNode1677Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 392406075 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 392406076 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1678Value
def ProductNode1679 : WideExact := ProductNode1673 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode1679Value : ProductNode1679 = (word 1297404534 978911780 316080285 1398748200 0 0 0 0) := by
  unfold ProductNode1679
  rw [ProductNode1673Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode1679Value
def ProductNode1680 : WideExact := ProductNode1665 * ProductNode1679
theorem ProductNode1680Value : ProductNode1680 = (word 83587712 2021663218 1188205137 114039444 0 0 0 0) := by
  unfold ProductNode1680
  rw [ProductNode1665Value,ProductNode1679Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 581716051 472921256 1979758595 1693301669 0 0 0 0 1297404534 978911780 316080285 1398748200 0 0 0 0 83587712 2021663218 1188205137 114039444 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1680Value
def ProductNode1681 : WideExact := ProductNode1657 * ProductNode1680
theorem ProductNode1681Value : ProductNode1681 = (word 1213377269 903352610 2026257091 99767749 0 0 0 0) := by
  unfold ProductNode1681
  rw [ProductNode1657Value,ProductNode1680Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 307395605 40801456 1154134494 1488237389 0 0 0 0 83587712 2021663218 1188205137 114039444 0 0 0 0 1213377269 903352610 2026257091 99767749 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1681Value
def ProductNode1682 : WideExact := ProductNode1649 * ProductNode1681
theorem ProductNode1682Value : ProductNode1682 = (word 1725719566 1389932342 745774504 1627411135 0 0 0 0) := by
  unfold ProductNode1682
  rw [ProductNode1649Value,ProductNode1681Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 716833972 1435634888 1273081092 1260939012 0 0 0 0 1213377269 903352610 2026257091 99767749 0 0 0 0 1725719566 1389932342 745774504 1627411135 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1682Value
def ProductNode1683 : WideExact := ProductNode1641 * ProductNode1682
theorem ProductNode1683Value : ProductNode1683 = (word 338689991 826892031 1968120211 1655971513 0 0 0 0) := by
  unfold ProductNode1683
  rw [ProductNode1641Value,ProductNode1682Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2102408845 1024283532 1313128506 127713358 0 0 0 0 1725719566 1389932342 745774504 1627411135 0 0 0 0 338689991 826892031 1968120211 1655971513 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1683Value
def ProductNode1684 : WideExact := ProductNode1633 * ProductNode1683
theorem ProductNode1684Value : ProductNode1684 = (word 924358911 1006671554 107401958 394667144 0 0 0 0) := by
  unfold ProductNode1684
  rw [ProductNode1633Value,ProductNode1683Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1928627489 116507144 201686800 853066014 0 0 0 0 338689991 826892031 1968120211 1655971513 0 0 0 0 924358911 1006671554 107401958 394667144 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1684Value
def ProductNode1685 : WideExact := (word 277653751 0 0 0 0 0 0 0) ^ 0
theorem ProductNode1685Value : ProductNode1685 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1685
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1685Value
def ProductNode1686 : WideExact := (word 277653751 0 0 0 0 0 0 0) ^ 1
theorem ProductNode1686Value : ProductNode1686 = (word 277653751 0 0 0 0 0 0 0) := by
  unfold ProductNode1686
  have hp := ProductNode1685Value
  change ((word 277653751 0 0 0 0 0 0 0)) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 277653751 0 0 0 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 277653751 0 0 0 0 0 0 0 277653751 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1686Value
def ProductNode1687 : WideExact := (word 277653751 0 0 0 0 0 0 0) ^ 2
theorem ProductNode1687Value : ProductNode1687 = (word 533783329 0 0 0 0 0 0 0) := by
  unfold ProductNode1687
  have hp := ProductNode1686Value
  change ((word 277653751 0 0 0 0 0 0 0)) ^ 1 = (word 277653751 0 0 0 0 0 0 0) at hp
  change (word 277653751 0 0 0 0 0 0 0) ^ 1 = (word 277653751 0 0 0 0 0 0 0) at hp
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 277653751 0 0 0 0 0 0 0 277653751 0 0 0 0 0 0 0 533783329 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1687Value
def ProductNode1688 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1687
theorem ProductNode1688Value : ProductNode1688 = (word 1067566658 0 0 0 0 0 0 0) := by
  unfold ProductNode1688
  rw [ProductNode1687Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 533783329 0 0 0 0 0 0 0 1067566658 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1688Value
def ProductNode1689 : WideExact := ProductNode1688 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1689Value : ProductNode1689 = (word 1067566657 0 0 0 0 0 0 0) := by
  unfold ProductNode1689
  rw [ProductNode1688Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1067566657 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1067566658 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1689Value
def ProductNode1690 : WideExact := ProductNode1689 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1690Value : ProductNode1690 = (word 1067566656 0 0 0 0 0 0 0) := by
  unfold ProductNode1690
  rw [ProductNode1689Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1067566656 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1067566657 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1690Value
def ProductNode1691 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode1690
theorem ProductNode1691Value : ProductNode1691 = (word 607004961 2111822172 1827262615 160581379 0 0 0 0) := by
  unfold ProductNode1691
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode1690Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 1067566656 0 0 0 0 0 0 0 607004961 2111822172 1827262615 160581379 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1691Value
def ProductNode1692 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1691
theorem ProductNode1692Value : ProductNode1692 = (word 607004962 2111822172 1827262615 160581379 0 0 0 0) := by
  unfold ProductNode1692
  rw [ProductNode1691Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 607004961 2111822172 1827262615 160581379 0 0 0 0 607004962 2111822172 1827262615 160581379 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1692Value
def ProductNode1693 : WideExact := ProductNode1689 ^ 0
theorem ProductNode1693Value : ProductNode1693 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1693
  rw [ProductNode1689Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1693Value
def ProductNode1694 : WideExact := ProductNode1689 ^ 1
theorem ProductNode1694Value : ProductNode1694 = (word 1067566657 0 0 0 0 0 0 0) := by
  unfold ProductNode1694
  have hp := ProductNode1693Value
  change (ProductNode1689) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1689Value] at hp
  rw [ProductNode1689Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1067566657 0 0 0 0 0 0 0 1067566657 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1694Value
def ProductNode1695 : WideExact := ProductNode1689 ^ 2
theorem ProductNode1695Value : ProductNode1695 = (word 351053855 0 0 0 0 0 0 0) := by
  unfold ProductNode1695
  have hp := ProductNode1694Value
  change (ProductNode1689) ^ 1 = (word 1067566657 0 0 0 0 0 0 0) at hp
  rw [ProductNode1689Value] at hp
  rw [ProductNode1689Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1067566657 0 0 0 0 0 0 0 1067566657 0 0 0 0 0 0 0 351053855 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1695Value
def ProductNode1696 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1695
theorem ProductNode1696Value : ProductNode1696 = (word 702107710 0 0 0 0 0 0 0) := by
  unfold ProductNode1696
  rw [ProductNode1695Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 351053855 0 0 0 0 0 0 0 702107710 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1696Value
def ProductNode1697 : WideExact := ProductNode1696 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1697Value : ProductNode1697 = (word 702107709 0 0 0 0 0 0 0) := by
  unfold ProductNode1697
  rw [ProductNode1696Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 702107709 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 702107710 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1697Value
def ProductNode1698 : WideExact := ProductNode1697 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1698Value : ProductNode1698 = (word 702107708 0 0 0 0 0 0 0) := by
  unfold ProductNode1698
  rw [ProductNode1697Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 702107708 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 702107709 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1698Value
def ProductNode1699 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode1698
theorem ProductNode1699Value : ProductNode1699 = (word 1917727410 863592961 224388365 1083691659 0 0 0 0) := by
  unfold ProductNode1699
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode1698Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 702107708 0 0 0 0 0 0 0 1917727410 863592961 224388365 1083691659 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1699Value
def ProductNode1700 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1699
theorem ProductNode1700Value : ProductNode1700 = (word 1917727411 863592961 224388365 1083691659 0 0 0 0) := by
  unfold ProductNode1700
  rw [ProductNode1699Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1917727410 863592961 224388365 1083691659 0 0 0 0 1917727411 863592961 224388365 1083691659 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1700Value
def ProductNode1701 : WideExact := ProductNode1697 ^ 0
theorem ProductNode1701Value : ProductNode1701 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1701
  rw [ProductNode1697Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1701Value
def ProductNode1702 : WideExact := ProductNode1697 ^ 1
theorem ProductNode1702Value : ProductNode1702 = (word 702107709 0 0 0 0 0 0 0) := by
  unfold ProductNode1702
  have hp := ProductNode1701Value
  change (ProductNode1697) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1697Value] at hp
  rw [ProductNode1697Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 702107709 0 0 0 0 0 0 0 702107709 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1702Value
def ProductNode1703 : WideExact := ProductNode1697 ^ 2
theorem ProductNode1703Value : ProductNode1703 = (word 943642338 0 0 0 0 0 0 0) := by
  unfold ProductNode1703
  have hp := ProductNode1702Value
  change (ProductNode1697) ^ 1 = (word 702107709 0 0 0 0 0 0 0) at hp
  rw [ProductNode1697Value] at hp
  rw [ProductNode1697Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 702107709 0 0 0 0 0 0 0 702107709 0 0 0 0 0 0 0 943642338 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1703Value
def ProductNode1704 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1703
theorem ProductNode1704Value : ProductNode1704 = (word 1887284676 0 0 0 0 0 0 0) := by
  unfold ProductNode1704
  rw [ProductNode1703Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 943642338 0 0 0 0 0 0 0 1887284676 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1704Value
def ProductNode1705 : WideExact := ProductNode1704 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1705Value : ProductNode1705 = (word 1887284675 0 0 0 0 0 0 0) := by
  unfold ProductNode1705
  rw [ProductNode1704Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1887284675 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1887284676 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1705Value
def ProductNode1706 : WideExact := ProductNode1705 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1706Value : ProductNode1706 = (word 1887284674 0 0 0 0 0 0 0) := by
  unfold ProductNode1706
  rw [ProductNode1705Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1887284674 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1887284675 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1706Value
def ProductNode1707 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode1706
theorem ProductNode1707Value : ProductNode1707 = (word 570319315 1691780902 798375059 619540933 0 0 0 0) := by
  unfold ProductNode1707
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode1706Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 1887284674 0 0 0 0 0 0 0 570319315 1691780902 798375059 619540933 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1707Value
def ProductNode1708 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1707
theorem ProductNode1708Value : ProductNode1708 = (word 570319316 1691780902 798375059 619540933 0 0 0 0) := by
  unfold ProductNode1708
  rw [ProductNode1707Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 570319315 1691780902 798375059 619540933 0 0 0 0 570319316 1691780902 798375059 619540933 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1708Value
def ProductNode1709 : WideExact := ProductNode1705 ^ 0
theorem ProductNode1709Value : ProductNode1709 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1709
  rw [ProductNode1705Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1709Value
def ProductNode1710 : WideExact := ProductNode1705 ^ 1
theorem ProductNode1710Value : ProductNode1710 = (word 1887284675 0 0 0 0 0 0 0) := by
  unfold ProductNode1710
  have hp := ProductNode1709Value
  change (ProductNode1705) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1705Value] at hp
  rw [ProductNode1705Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1887284675 0 0 0 0 0 0 0 1887284675 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1710Value
def ProductNode1711 : WideExact := ProductNode1705 ^ 2
theorem ProductNode1711Value : ProductNode1711 = (word 691768837 0 0 0 0 0 0 0) := by
  unfold ProductNode1711
  have hp := ProductNode1710Value
  change (ProductNode1705) ^ 1 = (word 1887284675 0 0 0 0 0 0 0) at hp
  rw [ProductNode1705Value] at hp
  rw [ProductNode1705Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1887284675 0 0 0 0 0 0 0 1887284675 0 0 0 0 0 0 0 691768837 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1711Value
def ProductNode1712 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1711
theorem ProductNode1712Value : ProductNode1712 = (word 1383537674 0 0 0 0 0 0 0) := by
  unfold ProductNode1712
  rw [ProductNode1711Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 691768837 0 0 0 0 0 0 0 1383537674 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1712Value
def ProductNode1713 : WideExact := ProductNode1712 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1713Value : ProductNode1713 = (word 1383537673 0 0 0 0 0 0 0) := by
  unfold ProductNode1713
  rw [ProductNode1712Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1383537673 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1383537674 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1713Value
def ProductNode1714 : WideExact := ProductNode1713 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1714Value : ProductNode1714 = (word 1383537672 0 0 0 0 0 0 0) := by
  unfold ProductNode1714
  rw [ProductNode1713Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1383537672 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1383537673 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1714Value
def ProductNode1715 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode1714
theorem ProductNode1715Value : ProductNode1715 = (word 975713384 1993817252 1010787801 2112280233 0 0 0 0) := by
  unfold ProductNode1715
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode1714Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 1383537672 0 0 0 0 0 0 0 975713384 1993817252 1010787801 2112280233 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1715Value
def ProductNode1716 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1715
theorem ProductNode1716Value : ProductNode1716 = (word 975713385 1993817252 1010787801 2112280233 0 0 0 0) := by
  unfold ProductNode1716
  rw [ProductNode1715Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 975713384 1993817252 1010787801 2112280233 0 0 0 0 975713385 1993817252 1010787801 2112280233 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1716Value
def ProductNode1717 : WideExact := ProductNode1713 ^ 0
theorem ProductNode1717Value : ProductNode1717 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1717
  rw [ProductNode1713Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1717Value
def ProductNode1718 : WideExact := ProductNode1713 ^ 1
theorem ProductNode1718Value : ProductNode1718 = (word 1383537673 0 0 0 0 0 0 0) := by
  unfold ProductNode1718
  have hp := ProductNode1717Value
  change (ProductNode1713) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1713Value] at hp
  rw [ProductNode1713Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1383537673 0 0 0 0 0 0 0 1383537673 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1718Value
def ProductNode1719 : WideExact := ProductNode1713 ^ 2
theorem ProductNode1719Value : ProductNode1719 = (word 210830099 0 0 0 0 0 0 0) := by
  unfold ProductNode1719
  have hp := ProductNode1718Value
  change (ProductNode1713) ^ 1 = (word 1383537673 0 0 0 0 0 0 0) at hp
  rw [ProductNode1713Value] at hp
  rw [ProductNode1713Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1383537673 0 0 0 0 0 0 0 1383537673 0 0 0 0 0 0 0 210830099 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1719Value
def ProductNode1720 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1719
theorem ProductNode1720Value : ProductNode1720 = (word 421660198 0 0 0 0 0 0 0) := by
  unfold ProductNode1720
  rw [ProductNode1719Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 210830099 0 0 0 0 0 0 0 421660198 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1720Value
def ProductNode1721 : WideExact := ProductNode1720 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1721Value : ProductNode1721 = (word 421660197 0 0 0 0 0 0 0) := by
  unfold ProductNode1721
  rw [ProductNode1720Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 421660197 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 421660198 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1721Value
def ProductNode1722 : WideExact := ProductNode1721 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1722Value : ProductNode1722 = (word 421660196 0 0 0 0 0 0 0) := by
  unfold ProductNode1722
  rw [ProductNode1721Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 421660196 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 421660197 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1722Value
def ProductNode1723 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode1722
theorem ProductNode1723Value : ProductNode1723 = (word 387080347 388028779 1892860620 229166707 0 0 0 0) := by
  unfold ProductNode1723
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode1722Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 421660196 0 0 0 0 0 0 0 387080347 388028779 1892860620 229166707 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1723Value
def ProductNode1724 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1723
theorem ProductNode1724Value : ProductNode1724 = (word 387080348 388028779 1892860620 229166707 0 0 0 0) := by
  unfold ProductNode1724
  rw [ProductNode1723Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 387080347 388028779 1892860620 229166707 0 0 0 0 387080348 388028779 1892860620 229166707 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1724Value
end AspisRefine.PinnedArithmetic
