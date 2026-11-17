import AspisPinnedProductChunk21
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1
def ProductNode1650 : WideExact := ProductNode1649 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1650Value : ProductNode1650 = (word 685640779 0 0 0 0 0 0 0) := by
  unfold ProductNode1650
  rw [ProductNode1649Value]
  exact product_sub (word 685640780 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 685640779 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 685640779 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 685640780 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1650Value
def ProductNode1651 : WideExact := ProductNode1650 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1651Value : ProductNode1651 = (word 685640778 0 0 0 0 0 0 0) := by
  unfold ProductNode1651
  rw [ProductNode1650Value]
  exact product_sub (word 685640779 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 685640778 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 685640778 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 685640779 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1651Value
def ProductNode1652 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode1651
theorem ProductNode1652Value : ProductNode1652 = (word 581716050 472921256 1979758595 1693301669 0 0 0 0) := by
  unfold ProductNode1652
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode1651Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 685640778 0 0 0 0 0 0 0 581716050 472921256 1979758595 1693301669 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1652Value
def ProductNode1653 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1652
theorem ProductNode1653Value : ProductNode1653 = (word 581716051 472921256 1979758595 1693301669 0 0 0 0) := by
  unfold ProductNode1653
  rw [ProductNode1652Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 581716050 472921256 1979758595 1693301669 0 0 0 0 581716051 472921256 1979758595 1693301669 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1653Value
def ProductNode1654 : WideExact := ProductNode1650 ^ 0
theorem ProductNode1654Value : ProductNode1654 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1654
  rw [ProductNode1650Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1654Value
def ProductNode1655 : WideExact := ProductNode1650 ^ 1
theorem ProductNode1655Value : ProductNode1655 = (word 685640779 0 0 0 0 0 0 0) := by
  unfold ProductNode1655
  have hp := ProductNode1654Value
  change (ProductNode1650) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1650Value] at hp
  rw [ProductNode1650Value]
  exact product_power (word 685640779 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 685640779 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 685640779 0 0 0 0 0 0 0 685640779 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1655Value
def ProductNode1656 : WideExact := ProductNode1650 ^ 2
theorem ProductNode1656Value : ProductNode1656 = (word 1337419482 0 0 0 0 0 0 0) := by
  unfold ProductNode1656
  have hp := ProductNode1655Value
  change (ProductNode1650) ^ 1 = (word 685640779 0 0 0 0 0 0 0) at hp
  rw [ProductNode1650Value] at hp
  rw [ProductNode1650Value]
  exact product_power (word 685640779 0 0 0 0 0 0 0) (word 685640779 0 0 0 0 0 0 0) (word 1337419482 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 685640779 0 0 0 0 0 0 0 685640779 0 0 0 0 0 0 0 1337419482 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1656Value
def ProductNode1657 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1656
theorem ProductNode1657Value : ProductNode1657 = (word 527355317 0 0 0 0 0 0 0) := by
  unfold ProductNode1657
  rw [ProductNode1656Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1337419482 0 0 0 0 0 0 0 527355317 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1657Value
def ProductNode1658 : WideExact := ProductNode1657 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1658Value : ProductNode1658 = (word 527355316 0 0 0 0 0 0 0) := by
  unfold ProductNode1658
  rw [ProductNode1657Value]
  exact product_sub (word 527355317 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 527355316 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 527355316 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 527355317 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1658Value
def ProductNode1659 : WideExact := ProductNode1658 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1659Value : ProductNode1659 = (word 527355315 0 0 0 0 0 0 0) := by
  unfold ProductNode1659
  rw [ProductNode1658Value]
  exact product_sub (word 527355316 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 527355315 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 527355315 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 527355316 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1659Value
def ProductNode1660 : WideExact := (LiteralOpeningView.eK Final05Point) * ProductNode1659
theorem ProductNode1660Value : ProductNode1660 = (word 1297404533 978911780 316080285 1398748200 0 0 0 0) := by
  unfold ProductNode1660
  rw [show (LiteralOpeningView.eK Final05Point) = (word 639854340 1505613629 721457992 715650501 0 0 0 0) from rfl]
  rw [ProductNode1659Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 527355315 0 0 0 0 0 0 0 1297404533 978911780 316080285 1398748200 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1660Value
def ProductNode1661 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1660
theorem ProductNode1661Value : ProductNode1661 = (word 1297404534 978911780 316080285 1398748200 0 0 0 0) := by
  unfold ProductNode1661
  rw [ProductNode1660Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1297404533 978911780 316080285 1398748200 0 0 0 0 1297404534 978911780 316080285 1398748200 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1661Value
def ProductNode1662 : WideExact := ProductNode1658 ^ 0
theorem ProductNode1662Value : ProductNode1662 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1662
  rw [ProductNode1658Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1662Value
def ProductNode1663 : WideExact := ProductNode1658 ^ 1
theorem ProductNode1663Value : ProductNode1663 = (word 527355316 0 0 0 0 0 0 0) := by
  unfold ProductNode1663
  have hp := ProductNode1662Value
  change (ProductNode1658) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1658Value] at hp
  rw [ProductNode1658Value]
  exact product_power (word 527355316 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 527355316 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 527355316 0 0 0 0 0 0 0 527355316 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1663Value
def ProductNode1664 : WideExact := ProductNode1658 ^ 2
theorem ProductNode1664Value : ProductNode1664 = (word 196203038 0 0 0 0 0 0 0) := by
  unfold ProductNode1664
  have hp := ProductNode1663Value
  change (ProductNode1658) ^ 1 = (word 527355316 0 0 0 0 0 0 0) at hp
  rw [ProductNode1658Value] at hp
  rw [ProductNode1658Value]
  exact product_power (word 527355316 0 0 0 0 0 0 0) (word 527355316 0 0 0 0 0 0 0) (word 196203038 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 527355316 0 0 0 0 0 0 0 527355316 0 0 0 0 0 0 0 196203038 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1664Value
def ProductNode1665 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1664
theorem ProductNode1665Value : ProductNode1665 = (word 392406076 0 0 0 0 0 0 0) := by
  unfold ProductNode1665
  rw [ProductNode1664Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 196203038 0 0 0 0 0 0 0 392406076 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1665Value
def ProductNode1666 : WideExact := ProductNode1665 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1666Value : ProductNode1666 = (word 392406075 0 0 0 0 0 0 0) := by
  unfold ProductNode1666
  rw [ProductNode1665Value]
  exact product_sub (word 392406076 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 392406075 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 392406075 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 392406076 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1666Value
def ProductNode1667 : WideExact := ProductNode1661 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode1667Value : ProductNode1667 = (word 1297404534 978911780 316080285 1398748200 0 0 0 0) := by
  unfold ProductNode1667
  rw [ProductNode1661Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode1667Value
def ProductNode1668 : WideExact := ProductNode1653 * ProductNode1667
theorem ProductNode1668Value : ProductNode1668 = (word 83587712 2021663218 1188205137 114039444 0 0 0 0) := by
  unfold ProductNode1668
  rw [ProductNode1653Value,ProductNode1667Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 581716051 472921256 1979758595 1693301669 0 0 0 0 1297404534 978911780 316080285 1398748200 0 0 0 0 83587712 2021663218 1188205137 114039444 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1668Value
def ProductNode1669 : WideExact := ProductNode1645 * ProductNode1668
theorem ProductNode1669Value : ProductNode1669 = (word 1213377269 903352610 2026257091 99767749 0 0 0 0) := by
  unfold ProductNode1669
  rw [ProductNode1645Value,ProductNode1668Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 307395605 40801456 1154134494 1488237389 0 0 0 0 83587712 2021663218 1188205137 114039444 0 0 0 0 1213377269 903352610 2026257091 99767749 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1669Value
def ProductNode1670 : WideExact := ProductNode1637 * ProductNode1669
theorem ProductNode1670Value : ProductNode1670 = (word 1725719566 1389932342 745774504 1627411135 0 0 0 0) := by
  unfold ProductNode1670
  rw [ProductNode1637Value,ProductNode1669Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 716833972 1435634888 1273081092 1260939012 0 0 0 0 1213377269 903352610 2026257091 99767749 0 0 0 0 1725719566 1389932342 745774504 1627411135 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1670Value
def ProductNode1671 : WideExact := ProductNode1629 * ProductNode1670
theorem ProductNode1671Value : ProductNode1671 = (word 338689991 826892031 1968120211 1655971513 0 0 0 0) := by
  unfold ProductNode1671
  rw [ProductNode1629Value,ProductNode1670Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2102408845 1024283532 1313128506 127713358 0 0 0 0 1725719566 1389932342 745774504 1627411135 0 0 0 0 338689991 826892031 1968120211 1655971513 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1671Value
def ProductNode1672 : WideExact := ProductNode1621 * ProductNode1671
theorem ProductNode1672Value : ProductNode1672 = (word 924358911 1006671554 107401958 394667144 0 0 0 0) := by
  unfold ProductNode1672
  rw [ProductNode1621Value,ProductNode1671Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1928627489 116507144 201686800 853066014 0 0 0 0 338689991 826892031 1968120211 1655971513 0 0 0 0 924358911 1006671554 107401958 394667144 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1672Value
def ProductNode1673 : WideExact := (word 277653751 0 0 0 0 0 0 0) ^ 0
theorem ProductNode1673Value : ProductNode1673 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1673
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1673Value
def ProductNode1674 : WideExact := (word 277653751 0 0 0 0 0 0 0) ^ 1
theorem ProductNode1674Value : ProductNode1674 = (word 277653751 0 0 0 0 0 0 0) := by
  unfold ProductNode1674
  have hp := ProductNode1673Value
  change ((word 277653751 0 0 0 0 0 0 0)) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 277653751 0 0 0 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  exact product_power (word 277653751 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 277653751 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 277653751 0 0 0 0 0 0 0 277653751 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1674Value
def ProductNode1675 : WideExact := (word 277653751 0 0 0 0 0 0 0) ^ 2
theorem ProductNode1675Value : ProductNode1675 = (word 533783329 0 0 0 0 0 0 0) := by
  unfold ProductNode1675
  have hp := ProductNode1674Value
  change ((word 277653751 0 0 0 0 0 0 0)) ^ 1 = (word 277653751 0 0 0 0 0 0 0) at hp
  change (word 277653751 0 0 0 0 0 0 0) ^ 1 = (word 277653751 0 0 0 0 0 0 0) at hp
  exact product_power (word 277653751 0 0 0 0 0 0 0) (word 277653751 0 0 0 0 0 0 0) (word 533783329 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 277653751 0 0 0 0 0 0 0 277653751 0 0 0 0 0 0 0 533783329 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1675Value
def ProductNode1676 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1675
theorem ProductNode1676Value : ProductNode1676 = (word 1067566658 0 0 0 0 0 0 0) := by
  unfold ProductNode1676
  rw [ProductNode1675Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 533783329 0 0 0 0 0 0 0 1067566658 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1676Value
def ProductNode1677 : WideExact := ProductNode1676 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1677Value : ProductNode1677 = (word 1067566657 0 0 0 0 0 0 0) := by
  unfold ProductNode1677
  rw [ProductNode1676Value]
  exact product_sub (word 1067566658 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1067566657 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1067566657 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1067566658 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1677Value
def ProductNode1678 : WideExact := ProductNode1677 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1678Value : ProductNode1678 = (word 1067566656 0 0 0 0 0 0 0) := by
  unfold ProductNode1678
  rw [ProductNode1677Value]
  exact product_sub (word 1067566657 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1067566656 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1067566656 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1067566657 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1678Value
def ProductNode1679 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode1678
theorem ProductNode1679Value : ProductNode1679 = (word 607004961 2111822172 1827262615 160581379 0 0 0 0) := by
  unfold ProductNode1679
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode1678Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 1067566656 0 0 0 0 0 0 0 607004961 2111822172 1827262615 160581379 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1679Value
def ProductNode1680 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1679
theorem ProductNode1680Value : ProductNode1680 = (word 607004962 2111822172 1827262615 160581379 0 0 0 0) := by
  unfold ProductNode1680
  rw [ProductNode1679Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 607004961 2111822172 1827262615 160581379 0 0 0 0 607004962 2111822172 1827262615 160581379 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1680Value
def ProductNode1681 : WideExact := ProductNode1677 ^ 0
theorem ProductNode1681Value : ProductNode1681 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1681
  rw [ProductNode1677Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1681Value
def ProductNode1682 : WideExact := ProductNode1677 ^ 1
theorem ProductNode1682Value : ProductNode1682 = (word 1067566657 0 0 0 0 0 0 0) := by
  unfold ProductNode1682
  have hp := ProductNode1681Value
  change (ProductNode1677) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1677Value] at hp
  rw [ProductNode1677Value]
  exact product_power (word 1067566657 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1067566657 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1067566657 0 0 0 0 0 0 0 1067566657 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1682Value
def ProductNode1683 : WideExact := ProductNode1677 ^ 2
theorem ProductNode1683Value : ProductNode1683 = (word 351053855 0 0 0 0 0 0 0) := by
  unfold ProductNode1683
  have hp := ProductNode1682Value
  change (ProductNode1677) ^ 1 = (word 1067566657 0 0 0 0 0 0 0) at hp
  rw [ProductNode1677Value] at hp
  rw [ProductNode1677Value]
  exact product_power (word 1067566657 0 0 0 0 0 0 0) (word 1067566657 0 0 0 0 0 0 0) (word 351053855 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1067566657 0 0 0 0 0 0 0 1067566657 0 0 0 0 0 0 0 351053855 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1683Value
def ProductNode1684 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1683
theorem ProductNode1684Value : ProductNode1684 = (word 702107710 0 0 0 0 0 0 0) := by
  unfold ProductNode1684
  rw [ProductNode1683Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 351053855 0 0 0 0 0 0 0 702107710 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1684Value
def ProductNode1685 : WideExact := ProductNode1684 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1685Value : ProductNode1685 = (word 702107709 0 0 0 0 0 0 0) := by
  unfold ProductNode1685
  rw [ProductNode1684Value]
  exact product_sub (word 702107710 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 702107709 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 702107709 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 702107710 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1685Value
def ProductNode1686 : WideExact := ProductNode1685 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1686Value : ProductNode1686 = (word 702107708 0 0 0 0 0 0 0) := by
  unfold ProductNode1686
  rw [ProductNode1685Value]
  exact product_sub (word 702107709 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 702107708 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 702107708 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 702107709 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1686Value
def ProductNode1687 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode1686
theorem ProductNode1687Value : ProductNode1687 = (word 1917727410 863592961 224388365 1083691659 0 0 0 0) := by
  unfold ProductNode1687
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode1686Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 702107708 0 0 0 0 0 0 0 1917727410 863592961 224388365 1083691659 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1687Value
def ProductNode1688 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1687
theorem ProductNode1688Value : ProductNode1688 = (word 1917727411 863592961 224388365 1083691659 0 0 0 0) := by
  unfold ProductNode1688
  rw [ProductNode1687Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1917727410 863592961 224388365 1083691659 0 0 0 0 1917727411 863592961 224388365 1083691659 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1688Value
def ProductNode1689 : WideExact := ProductNode1685 ^ 0
theorem ProductNode1689Value : ProductNode1689 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1689
  rw [ProductNode1685Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1689Value
def ProductNode1690 : WideExact := ProductNode1685 ^ 1
theorem ProductNode1690Value : ProductNode1690 = (word 702107709 0 0 0 0 0 0 0) := by
  unfold ProductNode1690
  have hp := ProductNode1689Value
  change (ProductNode1685) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1685Value] at hp
  rw [ProductNode1685Value]
  exact product_power (word 702107709 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 702107709 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 702107709 0 0 0 0 0 0 0 702107709 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1690Value
def ProductNode1691 : WideExact := ProductNode1685 ^ 2
theorem ProductNode1691Value : ProductNode1691 = (word 943642338 0 0 0 0 0 0 0) := by
  unfold ProductNode1691
  have hp := ProductNode1690Value
  change (ProductNode1685) ^ 1 = (word 702107709 0 0 0 0 0 0 0) at hp
  rw [ProductNode1685Value] at hp
  rw [ProductNode1685Value]
  exact product_power (word 702107709 0 0 0 0 0 0 0) (word 702107709 0 0 0 0 0 0 0) (word 943642338 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 702107709 0 0 0 0 0 0 0 702107709 0 0 0 0 0 0 0 943642338 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1691Value
def ProductNode1692 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1691
theorem ProductNode1692Value : ProductNode1692 = (word 1887284676 0 0 0 0 0 0 0) := by
  unfold ProductNode1692
  rw [ProductNode1691Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 943642338 0 0 0 0 0 0 0 1887284676 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1692Value
def ProductNode1693 : WideExact := ProductNode1692 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1693Value : ProductNode1693 = (word 1887284675 0 0 0 0 0 0 0) := by
  unfold ProductNode1693
  rw [ProductNode1692Value]
  exact product_sub (word 1887284676 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1887284675 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1887284675 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1887284676 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1693Value
def ProductNode1694 : WideExact := ProductNode1693 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1694Value : ProductNode1694 = (word 1887284674 0 0 0 0 0 0 0) := by
  unfold ProductNode1694
  rw [ProductNode1693Value]
  exact product_sub (word 1887284675 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1887284674 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1887284674 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1887284675 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1694Value
def ProductNode1695 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode1694
theorem ProductNode1695Value : ProductNode1695 = (word 570319315 1691780902 798375059 619540933 0 0 0 0) := by
  unfold ProductNode1695
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode1694Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 1887284674 0 0 0 0 0 0 0 570319315 1691780902 798375059 619540933 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1695Value
def ProductNode1696 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1695
theorem ProductNode1696Value : ProductNode1696 = (word 570319316 1691780902 798375059 619540933 0 0 0 0) := by
  unfold ProductNode1696
  rw [ProductNode1695Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 570319315 1691780902 798375059 619540933 0 0 0 0 570319316 1691780902 798375059 619540933 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1696Value
def ProductNode1697 : WideExact := ProductNode1693 ^ 0
theorem ProductNode1697Value : ProductNode1697 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1697
  rw [ProductNode1693Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1697Value
def ProductNode1698 : WideExact := ProductNode1693 ^ 1
theorem ProductNode1698Value : ProductNode1698 = (word 1887284675 0 0 0 0 0 0 0) := by
  unfold ProductNode1698
  have hp := ProductNode1697Value
  change (ProductNode1693) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1693Value] at hp
  rw [ProductNode1693Value]
  exact product_power (word 1887284675 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1887284675 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1887284675 0 0 0 0 0 0 0 1887284675 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1698Value
def ProductNode1699 : WideExact := ProductNode1693 ^ 2
theorem ProductNode1699Value : ProductNode1699 = (word 691768837 0 0 0 0 0 0 0) := by
  unfold ProductNode1699
  have hp := ProductNode1698Value
  change (ProductNode1693) ^ 1 = (word 1887284675 0 0 0 0 0 0 0) at hp
  rw [ProductNode1693Value] at hp
  rw [ProductNode1693Value]
  exact product_power (word 1887284675 0 0 0 0 0 0 0) (word 1887284675 0 0 0 0 0 0 0) (word 691768837 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1887284675 0 0 0 0 0 0 0 1887284675 0 0 0 0 0 0 0 691768837 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1699Value
def ProductNode1700 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1699
theorem ProductNode1700Value : ProductNode1700 = (word 1383537674 0 0 0 0 0 0 0) := by
  unfold ProductNode1700
  rw [ProductNode1699Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 691768837 0 0 0 0 0 0 0 1383537674 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1700Value
def ProductNode1701 : WideExact := ProductNode1700 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1701Value : ProductNode1701 = (word 1383537673 0 0 0 0 0 0 0) := by
  unfold ProductNode1701
  rw [ProductNode1700Value]
  exact product_sub (word 1383537674 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1383537673 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1383537673 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1383537674 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1701Value
def ProductNode1702 : WideExact := ProductNode1701 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1702Value : ProductNode1702 = (word 1383537672 0 0 0 0 0 0 0) := by
  unfold ProductNode1702
  rw [ProductNode1701Value]
  exact product_sub (word 1383537673 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1383537672 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1383537672 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1383537673 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1702Value
def ProductNode1703 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode1702
theorem ProductNode1703Value : ProductNode1703 = (word 975713384 1993817252 1010787801 2112280233 0 0 0 0) := by
  unfold ProductNode1703
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode1702Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 1383537672 0 0 0 0 0 0 0 975713384 1993817252 1010787801 2112280233 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1703Value
def ProductNode1704 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1703
theorem ProductNode1704Value : ProductNode1704 = (word 975713385 1993817252 1010787801 2112280233 0 0 0 0) := by
  unfold ProductNode1704
  rw [ProductNode1703Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 975713384 1993817252 1010787801 2112280233 0 0 0 0 975713385 1993817252 1010787801 2112280233 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1704Value
def ProductNode1705 : WideExact := ProductNode1701 ^ 0
theorem ProductNode1705Value : ProductNode1705 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1705
  rw [ProductNode1701Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1705Value
def ProductNode1706 : WideExact := ProductNode1701 ^ 1
theorem ProductNode1706Value : ProductNode1706 = (word 1383537673 0 0 0 0 0 0 0) := by
  unfold ProductNode1706
  have hp := ProductNode1705Value
  change (ProductNode1701) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1701Value] at hp
  rw [ProductNode1701Value]
  exact product_power (word 1383537673 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1383537673 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1383537673 0 0 0 0 0 0 0 1383537673 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1706Value
def ProductNode1707 : WideExact := ProductNode1701 ^ 2
theorem ProductNode1707Value : ProductNode1707 = (word 210830099 0 0 0 0 0 0 0) := by
  unfold ProductNode1707
  have hp := ProductNode1706Value
  change (ProductNode1701) ^ 1 = (word 1383537673 0 0 0 0 0 0 0) at hp
  rw [ProductNode1701Value] at hp
  rw [ProductNode1701Value]
  exact product_power (word 1383537673 0 0 0 0 0 0 0) (word 1383537673 0 0 0 0 0 0 0) (word 210830099 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1383537673 0 0 0 0 0 0 0 1383537673 0 0 0 0 0 0 0 210830099 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1707Value
def ProductNode1708 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1707
theorem ProductNode1708Value : ProductNode1708 = (word 421660198 0 0 0 0 0 0 0) := by
  unfold ProductNode1708
  rw [ProductNode1707Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 210830099 0 0 0 0 0 0 0 421660198 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1708Value
def ProductNode1709 : WideExact := ProductNode1708 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1709Value : ProductNode1709 = (word 421660197 0 0 0 0 0 0 0) := by
  unfold ProductNode1709
  rw [ProductNode1708Value]
  exact product_sub (word 421660198 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 421660197 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 421660197 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 421660198 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1709Value
def ProductNode1710 : WideExact := ProductNode1709 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1710Value : ProductNode1710 = (word 421660196 0 0 0 0 0 0 0) := by
  unfold ProductNode1710
  rw [ProductNode1709Value]
  exact product_sub (word 421660197 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 421660196 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 421660196 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 421660197 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1710Value
def ProductNode1711 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode1710
theorem ProductNode1711Value : ProductNode1711 = (word 387080347 388028779 1892860620 229166707 0 0 0 0) := by
  unfold ProductNode1711
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode1710Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 421660196 0 0 0 0 0 0 0 387080347 388028779 1892860620 229166707 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1711Value
def ProductNode1712 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1711
theorem ProductNode1712Value : ProductNode1712 = (word 387080348 388028779 1892860620 229166707 0 0 0 0) := by
  unfold ProductNode1712
  rw [ProductNode1711Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 387080347 388028779 1892860620 229166707 0 0 0 0 387080348 388028779 1892860620 229166707 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1712Value
def ProductNode1713 : WideExact := ProductNode1709 ^ 0
theorem ProductNode1713Value : ProductNode1713 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1713
  rw [ProductNode1709Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1713Value
def ProductNode1714 : WideExact := ProductNode1709 ^ 1
theorem ProductNode1714Value : ProductNode1714 = (word 421660197 0 0 0 0 0 0 0) := by
  unfold ProductNode1714
  have hp := ProductNode1713Value
  change (ProductNode1709) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1709Value] at hp
  rw [ProductNode1709Value]
  exact product_power (word 421660197 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 421660197 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 421660197 0 0 0 0 0 0 0 421660197 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1714Value
def ProductNode1715 : WideExact := ProductNode1709 ^ 2
theorem ProductNode1715Value : ProductNode1715 = (word 1625887946 0 0 0 0 0 0 0) := by
  unfold ProductNode1715
  have hp := ProductNode1714Value
  change (ProductNode1709) ^ 1 = (word 421660197 0 0 0 0 0 0 0) at hp
  rw [ProductNode1709Value] at hp
  rw [ProductNode1709Value]
  exact product_power (word 421660197 0 0 0 0 0 0 0) (word 421660197 0 0 0 0 0 0 0) (word 1625887946 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 421660197 0 0 0 0 0 0 0 421660197 0 0 0 0 0 0 0 1625887946 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1715Value
def ProductNode1716 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1715
theorem ProductNode1716Value : ProductNode1716 = (word 1104292245 0 0 0 0 0 0 0) := by
  unfold ProductNode1716
  rw [ProductNode1715Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1625887946 0 0 0 0 0 0 0 1104292245 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1716Value
def ProductNode1717 : WideExact := ProductNode1716 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1717Value : ProductNode1717 = (word 1104292244 0 0 0 0 0 0 0) := by
  unfold ProductNode1717
  rw [ProductNode1716Value]
  exact product_sub (word 1104292245 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1104292244 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1104292244 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1104292245 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1717Value
def ProductNode1718 : WideExact := ProductNode1717 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1718Value : ProductNode1718 = (word 1104292243 0 0 0 0 0 0 0) := by
  unfold ProductNode1718
  rw [ProductNode1717Value]
  exact product_sub (word 1104292244 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1104292243 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1104292243 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1104292244 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1718Value
def ProductNode1719 : WideExact := (LiteralOpeningView.eK Final05Point) * ProductNode1718
theorem ProductNode1719Value : ProductNode1719 = (word 716727316 715857135 2014838795 458752343 0 0 0 0) := by
  unfold ProductNode1719
  rw [show (LiteralOpeningView.eK Final05Point) = (word 639854340 1505613629 721457992 715650501 0 0 0 0) from rfl]
  rw [ProductNode1718Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 1104292243 0 0 0 0 0 0 0 716727316 715857135 2014838795 458752343 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1719Value
def ProductNode1720 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1719
theorem ProductNode1720Value : ProductNode1720 = (word 716727317 715857135 2014838795 458752343 0 0 0 0) := by
  unfold ProductNode1720
  rw [ProductNode1719Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 716727316 715857135 2014838795 458752343 0 0 0 0 716727317 715857135 2014838795 458752343 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1720Value
def ProductNode1721 : WideExact := ProductNode1717 ^ 0
theorem ProductNode1721Value : ProductNode1721 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1721
  rw [ProductNode1717Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1721Value
def ProductNode1722 : WideExact := ProductNode1717 ^ 1
theorem ProductNode1722Value : ProductNode1722 = (word 1104292244 0 0 0 0 0 0 0) := by
  unfold ProductNode1722
  have hp := ProductNode1721Value
  change (ProductNode1717) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1717Value] at hp
  rw [ProductNode1717Value]
  exact product_power (word 1104292244 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1104292244 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1104292244 0 0 0 0 0 0 0 1104292244 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1722Value
def ProductNode1723 : WideExact := ProductNode1717 ^ 2
theorem ProductNode1723Value : ProductNode1723 = (word 124356827 0 0 0 0 0 0 0) := by
  unfold ProductNode1723
  have hp := ProductNode1722Value
  change (ProductNode1717) ^ 1 = (word 1104292244 0 0 0 0 0 0 0) at hp
  rw [ProductNode1717Value] at hp
  rw [ProductNode1717Value]
  exact product_power (word 1104292244 0 0 0 0 0 0 0) (word 1104292244 0 0 0 0 0 0 0) (word 124356827 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1104292244 0 0 0 0 0 0 0 1104292244 0 0 0 0 0 0 0 124356827 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1723Value
def ProductNode1724 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1723
theorem ProductNode1724Value : ProductNode1724 = (word 248713654 0 0 0 0 0 0 0) := by
  unfold ProductNode1724
  rw [ProductNode1723Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 124356827 0 0 0 0 0 0 0 248713654 0 0 0 0 0 0 0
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
