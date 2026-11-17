import AspisPinnedProductChunk23
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1
attribute [local irreducible] word
def ProductNode1800 : WideExact := ProductNode1767 * ProductNode1799
theorem ProductNode1800Value : ProductNode1800 = (word 111922432 518691928 2062436158 999037284 0 0 0 0) := by
  unfold ProductNode1800
  rw [ProductNode1767Value,ProductNode1799Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 462752346 44975326 1749127307 683234428 0 0 0 0 1409054470 133167977 1887682936 1283735403 0 0 0 0 111922432 518691928 2062436158 999037284 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1800Value
def ProductNode1801 : WideExact := ProductNode1759 * ProductNode1800
theorem ProductNode1801Value : ProductNode1801 = (word 671329760 1624734217 2059429489 828255498 0 0 0 0) := by
  unfold ProductNode1801
  rw [ProductNode1759Value,ProductNode1800Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1556427251 1399386067 1261118379 1962770114 0 0 0 0 111922432 518691928 2062436158 999037284 0 0 0 0 671329760 1624734217 2059429489 828255498 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1801Value
def ProductNode1802 : WideExact := ProductNode1751 * ProductNode1801
theorem ProductNode1802Value : ProductNode1802 = (word 602490417 751944443 1595517359 747005318 0 0 0 0) := by
  unfold ProductNode1802
  rw [ProductNode1751Value,ProductNode1801Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2123664842 1106488384 251293685 1143371780 0 0 0 0 671329760 1624734217 2059429489 828255498 0 0 0 0 602490417 751944443 1595517359 747005318 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1802Value
def ProductNode1803 : WideExact := (word 1296707027 0 0 0 0 0 0 0) ^ 0
theorem ProductNode1803Value : ProductNode1803 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1803
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1803Value
def ProductNode1804 : WideExact := (word 1296707027 0 0 0 0 0 0 0) ^ 1
theorem ProductNode1804Value : ProductNode1804 = (word 1296707027 0 0 0 0 0 0 0) := by
  unfold ProductNode1804
  have hp := ProductNode1803Value
  change ((word 1296707027 0 0 0 0 0 0 0)) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 1296707027 0 0 0 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1296707027 0 0 0 0 0 0 0 1296707027 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1804Value
def ProductNode1805 : WideExact := (word 1296707027 0 0 0 0 0 0 0) ^ 2
theorem ProductNode1805Value : ProductNode1805 = (word 584795656 0 0 0 0 0 0 0) := by
  unfold ProductNode1805
  have hp := ProductNode1804Value
  change ((word 1296707027 0 0 0 0 0 0 0)) ^ 1 = (word 1296707027 0 0 0 0 0 0 0) at hp
  change (word 1296707027 0 0 0 0 0 0 0) ^ 1 = (word 1296707027 0 0 0 0 0 0 0) at hp
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1296707027 0 0 0 0 0 0 0 1296707027 0 0 0 0 0 0 0 584795656 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1805Value
def ProductNode1806 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1805
theorem ProductNode1806Value : ProductNode1806 = (word 1169591312 0 0 0 0 0 0 0) := by
  unfold ProductNode1806
  rw [ProductNode1805Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 584795656 0 0 0 0 0 0 0 1169591312 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1806Value
def ProductNode1807 : WideExact := ProductNode1806 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1807Value : ProductNode1807 = (word 1169591311 0 0 0 0 0 0 0) := by
  unfold ProductNode1807
  rw [ProductNode1806Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1169591311 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1169591312 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1807Value
def ProductNode1808 : WideExact := ProductNode1807 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1808Value : ProductNode1808 = (word 1169591310 0 0 0 0 0 0 0) := by
  unfold ProductNode1808
  rw [ProductNode1807Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1169591310 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1169591311 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1808Value
def ProductNode1809 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode1808
theorem ProductNode1809Value : ProductNode1809 = (word 864541165 1540746497 1290127240 1213259994 0 0 0 0) := by
  unfold ProductNode1809
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode1808Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 1169591310 0 0 0 0 0 0 0 864541165 1540746497 1290127240 1213259994 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1809Value
def ProductNode1810 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1809
theorem ProductNode1810Value : ProductNode1810 = (word 864541166 1540746497 1290127240 1213259994 0 0 0 0) := by
  unfold ProductNode1810
  rw [ProductNode1809Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 864541165 1540746497 1290127240 1213259994 0 0 0 0 864541166 1540746497 1290127240 1213259994 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1810Value
def ProductNode1811 : WideExact := ProductNode1807 ^ 0
theorem ProductNode1811Value : ProductNode1811 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1811
  rw [ProductNode1807Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1811Value
def ProductNode1812 : WideExact := ProductNode1807 ^ 1
theorem ProductNode1812Value : ProductNode1812 = (word 1169591311 0 0 0 0 0 0 0) := by
  unfold ProductNode1812
  have hp := ProductNode1811Value
  change (ProductNode1807) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1807Value] at hp
  rw [ProductNode1807Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1169591311 0 0 0 0 0 0 0 1169591311 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1812Value
def ProductNode1813 : WideExact := ProductNode1807 ^ 2
theorem ProductNode1813Value : ProductNode1813 = (word 770456632 0 0 0 0 0 0 0) := by
  unfold ProductNode1813
  have hp := ProductNode1812Value
  change (ProductNode1807) ^ 1 = (word 1169591311 0 0 0 0 0 0 0) at hp
  rw [ProductNode1807Value] at hp
  rw [ProductNode1807Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1169591311 0 0 0 0 0 0 0 1169591311 0 0 0 0 0 0 0 770456632 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1813Value
def ProductNode1814 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1813
theorem ProductNode1814Value : ProductNode1814 = (word 1540913264 0 0 0 0 0 0 0) := by
  unfold ProductNode1814
  rw [ProductNode1813Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 770456632 0 0 0 0 0 0 0 1540913264 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1814Value
def ProductNode1815 : WideExact := ProductNode1814 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1815Value : ProductNode1815 = (word 1540913263 0 0 0 0 0 0 0) := by
  unfold ProductNode1815
  rw [ProductNode1814Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1540913263 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1540913264 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1815Value
def ProductNode1816 : WideExact := ProductNode1815 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1816Value : ProductNode1816 = (word 1540913262 0 0 0 0 0 0 0) := by
  unfold ProductNode1816
  rw [ProductNode1815Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1540913262 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1540913263 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1816Value
def ProductNode1817 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode1816
theorem ProductNode1817Value : ProductNode1817 = (word 1369680388 935132242 2091001334 354806645 0 0 0 0) := by
  unfold ProductNode1817
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode1816Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 1540913262 0 0 0 0 0 0 0 1369680388 935132242 2091001334 354806645 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1817Value
def ProductNode1818 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1817
theorem ProductNode1818Value : ProductNode1818 = (word 1369680389 935132242 2091001334 354806645 0 0 0 0) := by
  unfold ProductNode1818
  rw [ProductNode1817Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1369680388 935132242 2091001334 354806645 0 0 0 0 1369680389 935132242 2091001334 354806645 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1818Value
def ProductNode1819 : WideExact := ProductNode1815 ^ 0
theorem ProductNode1819Value : ProductNode1819 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1819
  rw [ProductNode1815Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1819Value
def ProductNode1820 : WideExact := ProductNode1815 ^ 1
theorem ProductNode1820Value : ProductNode1820 = (word 1540913263 0 0 0 0 0 0 0) := by
  unfold ProductNode1820
  have hp := ProductNode1819Value
  change (ProductNode1815) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1815Value] at hp
  rw [ProductNode1815Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1540913263 0 0 0 0 0 0 0 1540913263 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1820Value
def ProductNode1821 : WideExact := ProductNode1815 ^ 2
theorem ProductNode1821Value : ProductNode1821 = (word 534739318 0 0 0 0 0 0 0) := by
  unfold ProductNode1821
  have hp := ProductNode1820Value
  change (ProductNode1815) ^ 1 = (word 1540913263 0 0 0 0 0 0 0) at hp
  rw [ProductNode1815Value] at hp
  rw [ProductNode1815Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1540913263 0 0 0 0 0 0 0 1540913263 0 0 0 0 0 0 0 534739318 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1821Value
def ProductNode1822 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1821
theorem ProductNode1822Value : ProductNode1822 = (word 1069478636 0 0 0 0 0 0 0) := by
  unfold ProductNode1822
  rw [ProductNode1821Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 534739318 0 0 0 0 0 0 0 1069478636 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1822Value
def ProductNode1823 : WideExact := ProductNode1822 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1823Value : ProductNode1823 = (word 1069478635 0 0 0 0 0 0 0) := by
  unfold ProductNode1823
  rw [ProductNode1822Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1069478635 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1069478636 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1823Value
def ProductNode1824 : WideExact := ProductNode1823 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1824Value : ProductNode1824 = (word 1069478634 0 0 0 0 0 0 0) := by
  unfold ProductNode1824
  rw [ProductNode1823Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1069478634 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1069478635 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1824Value
def ProductNode1825 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode1824
theorem ProductNode1825Value : ProductNode1825 = (word 1738956306 1850061339 1164924595 1887556149 0 0 0 0) := by
  unfold ProductNode1825
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode1824Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 1069478634 0 0 0 0 0 0 0 1738956306 1850061339 1164924595 1887556149 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1825Value
def ProductNode1826 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1825
theorem ProductNode1826Value : ProductNode1826 = (word 1738956307 1850061339 1164924595 1887556149 0 0 0 0) := by
  unfold ProductNode1826
  rw [ProductNode1825Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1738956306 1850061339 1164924595 1887556149 0 0 0 0 1738956307 1850061339 1164924595 1887556149 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1826Value
def ProductNode1827 : WideExact := ProductNode1823 ^ 0
theorem ProductNode1827Value : ProductNode1827 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1827
  rw [ProductNode1823Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1827Value
def ProductNode1828 : WideExact := ProductNode1823 ^ 1
theorem ProductNode1828Value : ProductNode1828 = (word 1069478635 0 0 0 0 0 0 0) := by
  unfold ProductNode1828
  have hp := ProductNode1827Value
  change (ProductNode1823) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1823Value] at hp
  rw [ProductNode1823Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1069478635 0 0 0 0 0 0 0 1069478635 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1828Value
def ProductNode1829 : WideExact := ProductNode1823 ^ 2
theorem ProductNode1829Value : ProductNode1829 = (word 1158952883 0 0 0 0 0 0 0) := by
  unfold ProductNode1829
  have hp := ProductNode1828Value
  change (ProductNode1823) ^ 1 = (word 1069478635 0 0 0 0 0 0 0) at hp
  rw [ProductNode1823Value] at hp
  rw [ProductNode1823Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1069478635 0 0 0 0 0 0 0 1069478635 0 0 0 0 0 0 0 1158952883 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1829Value
def ProductNode1830 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1829
theorem ProductNode1830Value : ProductNode1830 = (word 170422119 0 0 0 0 0 0 0) := by
  unfold ProductNode1830
  rw [ProductNode1829Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1158952883 0 0 0 0 0 0 0 170422119 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1830Value
def ProductNode1831 : WideExact := ProductNode1830 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1831Value : ProductNode1831 = (word 170422118 0 0 0 0 0 0 0) := by
  unfold ProductNode1831
  rw [ProductNode1830Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 170422118 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 170422119 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1831Value
def ProductNode1832 : WideExact := ProductNode1831 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1832Value : ProductNode1832 = (word 170422117 0 0 0 0 0 0 0) := by
  unfold ProductNode1832
  rw [ProductNode1831Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 170422117 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 170422118 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1832Value
def ProductNode1833 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode1832
theorem ProductNode1833Value : ProductNode1833 = (word 50825320 2096030738 1989846342 1205368663 0 0 0 0) := by
  unfold ProductNode1833
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode1832Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 170422117 0 0 0 0 0 0 0 50825320 2096030738 1989846342 1205368663 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1833Value
def ProductNode1834 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1833
theorem ProductNode1834Value : ProductNode1834 = (word 50825321 2096030738 1989846342 1205368663 0 0 0 0) := by
  unfold ProductNode1834
  rw [ProductNode1833Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 50825320 2096030738 1989846342 1205368663 0 0 0 0 50825321 2096030738 1989846342 1205368663 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1834Value
def ProductNode1835 : WideExact := ProductNode1831 ^ 0
theorem ProductNode1835Value : ProductNode1835 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1835
  rw [ProductNode1831Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1835Value
def ProductNode1836 : WideExact := ProductNode1831 ^ 1
theorem ProductNode1836Value : ProductNode1836 = (word 170422118 0 0 0 0 0 0 0) := by
  unfold ProductNode1836
  have hp := ProductNode1835Value
  change (ProductNode1831) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1831Value] at hp
  rw [ProductNode1831Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 170422118 0 0 0 0 0 0 0 170422118 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1836Value
def ProductNode1837 : WideExact := ProductNode1831 ^ 2
theorem ProductNode1837Value : ProductNode1837 = (word 2032663249 0 0 0 0 0 0 0) := by
  unfold ProductNode1837
  have hp := ProductNode1836Value
  change (ProductNode1831) ^ 1 = (word 170422118 0 0 0 0 0 0 0) at hp
  rw [ProductNode1831Value] at hp
  rw [ProductNode1831Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 170422118 0 0 0 0 0 0 0 170422118 0 0 0 0 0 0 0 2032663249 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1837Value
def ProductNode1838 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1837
theorem ProductNode1838Value : ProductNode1838 = (word 1917842851 0 0 0 0 0 0 0) := by
  unfold ProductNode1838
  rw [ProductNode1837Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 2032663249 0 0 0 0 0 0 0 1917842851 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1838Value
def ProductNode1839 : WideExact := ProductNode1838 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1839Value : ProductNode1839 = (word 1917842850 0 0 0 0 0 0 0) := by
  unfold ProductNode1839
  rw [ProductNode1838Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1917842850 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1917842851 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1839Value
def ProductNode1840 : WideExact := ProductNode1839 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1840Value : ProductNode1840 = (word 1917842849 0 0 0 0 0 0 0) := by
  unfold ProductNode1840
  rw [ProductNode1839Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1917842849 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1917842850 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1840Value
def ProductNode1841 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode1840
theorem ProductNode1841Value : ProductNode1841 = (word 1161651801 748940612 399428880 441203856 0 0 0 0) := by
  unfold ProductNode1841
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode1840Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 1917842849 0 0 0 0 0 0 0 1161651801 748940612 399428880 441203856 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1841Value
def ProductNode1842 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1841
theorem ProductNode1842Value : ProductNode1842 = (word 1161651802 748940612 399428880 441203856 0 0 0 0) := by
  unfold ProductNode1842
  rw [ProductNode1841Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1161651801 748940612 399428880 441203856 0 0 0 0 1161651802 748940612 399428880 441203856 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1842Value
def ProductNode1843 : WideExact := ProductNode1839 ^ 0
theorem ProductNode1843Value : ProductNode1843 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1843
  rw [ProductNode1839Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1843Value
def ProductNode1844 : WideExact := ProductNode1839 ^ 1
theorem ProductNode1844Value : ProductNode1844 = (word 1917842850 0 0 0 0 0 0 0) := by
  unfold ProductNode1844
  have hp := ProductNode1843Value
  change (ProductNode1839) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1839Value] at hp
  rw [ProductNode1839Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1917842850 0 0 0 0 0 0 0 1917842850 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1844Value
def ProductNode1845 : WideExact := ProductNode1839 ^ 2
theorem ProductNode1845Value : ProductNode1845 = (word 868358656 0 0 0 0 0 0 0) := by
  unfold ProductNode1845
  have hp := ProductNode1844Value
  change (ProductNode1839) ^ 1 = (word 1917842850 0 0 0 0 0 0 0) at hp
  rw [ProductNode1839Value] at hp
  rw [ProductNode1839Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1917842850 0 0 0 0 0 0 0 1917842850 0 0 0 0 0 0 0 868358656 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1845Value
def ProductNode1846 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1845
theorem ProductNode1846Value : ProductNode1846 = (word 1736717312 0 0 0 0 0 0 0) := by
  unfold ProductNode1846
  rw [ProductNode1845Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 868358656 0 0 0 0 0 0 0 1736717312 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1846Value
def ProductNode1847 : WideExact := ProductNode1846 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1847Value : ProductNode1847 = (word 1736717311 0 0 0 0 0 0 0) := by
  unfold ProductNode1847
  rw [ProductNode1846Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1736717311 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1736717312 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1847Value
def ProductNode1848 : WideExact := ProductNode1847 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1848Value : ProductNode1848 = (word 1736717310 0 0 0 0 0 0 0) := by
  unfold ProductNode1848
  rw [ProductNode1847Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1736717310 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1736717311 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1848Value
def ProductNode1849 : WideExact := (LiteralOpeningView.eK Final05Point) * ProductNode1848
theorem ProductNode1849Value : ProductNode1849 = (word 1032708829 725887219 1406163459 1739542211 0 0 0 0) := by
  unfold ProductNode1849
  rw [show (LiteralOpeningView.eK Final05Point) = (word 639854340 1505613629 721457992 715650501 0 0 0 0) from rfl]
  rw [ProductNode1848Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 1736717310 0 0 0 0 0 0 0 1032708829 725887219 1406163459 1739542211 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1849Value
def ProductNode1850 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1849
theorem ProductNode1850Value : ProductNode1850 = (word 1032708830 725887219 1406163459 1739542211 0 0 0 0) := by
  unfold ProductNode1850
  rw [ProductNode1849Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1032708829 725887219 1406163459 1739542211 0 0 0 0 1032708830 725887219 1406163459 1739542211 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1850Value
def ProductNode1851 : WideExact := ProductNode1847 ^ 0
theorem ProductNode1851Value : ProductNode1851 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1851
  rw [ProductNode1847Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1851Value
def ProductNode1852 : WideExact := ProductNode1847 ^ 1
theorem ProductNode1852Value : ProductNode1852 = (word 1736717311 0 0 0 0 0 0 0) := by
  unfold ProductNode1852
  have hp := ProductNode1851Value
  change (ProductNode1847) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1847Value] at hp
  rw [ProductNode1847Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1736717311 0 0 0 0 0 0 0 1736717311 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1852Value
def ProductNode1853 : WideExact := ProductNode1847 ^ 2
theorem ProductNode1853Value : ProductNode1853 = (word 792650811 0 0 0 0 0 0 0) := by
  unfold ProductNode1853
  have hp := ProductNode1852Value
  change (ProductNode1847) ^ 1 = (word 1736717311 0 0 0 0 0 0 0) at hp
  rw [ProductNode1847Value] at hp
  rw [ProductNode1847Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1736717311 0 0 0 0 0 0 0 1736717311 0 0 0 0 0 0 0 792650811 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1853Value
def ProductNode1854 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1853
theorem ProductNode1854Value : ProductNode1854 = (word 1585301622 0 0 0 0 0 0 0) := by
  unfold ProductNode1854
  rw [ProductNode1853Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 792650811 0 0 0 0 0 0 0 1585301622 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1854Value
def ProductNode1855 : WideExact := ProductNode1854 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1855Value : ProductNode1855 = (word 1585301621 0 0 0 0 0 0 0) := by
  unfold ProductNode1855
  rw [ProductNode1854Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1585301621 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1585301622 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1855Value
def ProductNode1856 : WideExact := ProductNode1850 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode1856Value : ProductNode1856 = (word 1032708830 725887219 1406163459 1739542211 0 0 0 0) := by
  unfold ProductNode1856
  rw [ProductNode1850Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode1856Value
def ProductNode1857 : WideExact := ProductNode1842 * ProductNode1856
theorem ProductNode1857Value : ProductNode1857 = (word 531751904 389673544 436611132 1569567173 0 0 0 0) := by
  unfold ProductNode1857
  rw [ProductNode1842Value,ProductNode1856Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1161651802 748940612 399428880 441203856 0 0 0 0 1032708830 725887219 1406163459 1739542211 0 0 0 0 531751904 389673544 436611132 1569567173 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1857Value
def ProductNode1858 : WideExact := ProductNode1834 * ProductNode1857
theorem ProductNode1858Value : ProductNode1858 = (word 679452331 621333571 1810889054 1503472753 0 0 0 0) := by
  unfold ProductNode1858
  rw [ProductNode1834Value,ProductNode1857Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 50825321 2096030738 1989846342 1205368663 0 0 0 0 531751904 389673544 436611132 1569567173 0 0 0 0 679452331 621333571 1810889054 1503472753 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1858Value
def ProductNode1859 : WideExact := ProductNode1826 * ProductNode1858
theorem ProductNode1859Value : ProductNode1859 = (word 1139467789 14418302 1401762449 723094950 0 0 0 0) := by
  unfold ProductNode1859
  rw [ProductNode1826Value,ProductNode1858Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1738956307 1850061339 1164924595 1887556149 0 0 0 0 679452331 621333571 1810889054 1503472753 0 0 0 0 1139467789 14418302 1401762449 723094950 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1859Value
def ProductNode1860 : WideExact := ProductNode1818 * ProductNode1859
theorem ProductNode1860Value : ProductNode1860 = (word 585819513 2108358532 1740040415 1920194219 0 0 0 0) := by
  unfold ProductNode1860
  rw [ProductNode1818Value,ProductNode1859Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1369680389 935132242 2091001334 354806645 0 0 0 0 1139467789 14418302 1401762449 723094950 0 0 0 0 585819513 2108358532 1740040415 1920194219 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1860Value
def ProductNode1861 : WideExact := ProductNode1810 * ProductNode1860
theorem ProductNode1861Value : ProductNode1861 = (word 661296383 1864451463 2083004946 1821431376 0 0 0 0) := by
  unfold ProductNode1861
  rw [ProductNode1810Value,ProductNode1860Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 864541166 1540746497 1290127240 1213259994 0 0 0 0 585819513 2108358532 1740040415 1920194219 0 0 0 0 661296383 1864451463 2083004946 1821431376 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1861Value
def ProductNode1862 : WideExact := (word 2105298037 0 0 0 0 0 0 0) ^ 0
theorem ProductNode1862Value : ProductNode1862 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1862
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1862Value
def ProductNode1863 : WideExact := (word 2105298037 0 0 0 0 0 0 0) ^ 1
theorem ProductNode1863Value : ProductNode1863 = (word 2105298037 0 0 0 0 0 0 0) := by
  unfold ProductNode1863
  have hp := ProductNode1862Value
  change ((word 2105298037 0 0 0 0 0 0 0)) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 2105298037 0 0 0 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2105298037 0 0 0 0 0 0 0 2105298037 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1863Value
def ProductNode1864 : WideExact := (word 2105298037 0 0 0 0 0 0 0) ^ 2
theorem ProductNode1864Value : ProductNode1864 = (word 1697835906 0 0 0 0 0 0 0) := by
  unfold ProductNode1864
  have hp := ProductNode1863Value
  change ((word 2105298037 0 0 0 0 0 0 0)) ^ 1 = (word 2105298037 0 0 0 0 0 0 0) at hp
  change (word 2105298037 0 0 0 0 0 0 0) ^ 1 = (word 2105298037 0 0 0 0 0 0 0) at hp
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 2105298037 0 0 0 0 0 0 0 2105298037 0 0 0 0 0 0 0 1697835906 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1864Value
def ProductNode1865 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1864
theorem ProductNode1865Value : ProductNode1865 = (word 1248188165 0 0 0 0 0 0 0) := by
  unfold ProductNode1865
  rw [ProductNode1864Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1697835906 0 0 0 0 0 0 0 1248188165 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1865Value
def ProductNode1866 : WideExact := ProductNode1865 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1866Value : ProductNode1866 = (word 1248188164 0 0 0 0 0 0 0) := by
  unfold ProductNode1866
  rw [ProductNode1865Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1248188164 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1248188165 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1866Value
def ProductNode1867 : WideExact := ProductNode1866 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1867Value : ProductNode1867 = (word 1248188163 0 0 0 0 0 0 0) := by
  unfold ProductNode1867
  rw [ProductNode1866Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1248188163 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1248188164 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1867Value
def ProductNode1868 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode1867
theorem ProductNode1868Value : ProductNode1868 = (word 1346043074 1185333709 1111328577 1912581135 0 0 0 0) := by
  unfold ProductNode1868
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode1867Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 1248188163 0 0 0 0 0 0 0 1346043074 1185333709 1111328577 1912581135 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1868Value
def ProductNode1869 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1868
theorem ProductNode1869Value : ProductNode1869 = (word 1346043075 1185333709 1111328577 1912581135 0 0 0 0) := by
  unfold ProductNode1869
  rw [ProductNode1868Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1346043074 1185333709 1111328577 1912581135 0 0 0 0 1346043075 1185333709 1111328577 1912581135 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1869Value
def ProductNode1870 : WideExact := ProductNode1866 ^ 0
theorem ProductNode1870Value : ProductNode1870 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1870
  rw [ProductNode1866Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1870Value
def ProductNode1871 : WideExact := ProductNode1866 ^ 1
theorem ProductNode1871Value : ProductNode1871 = (word 1248188164 0 0 0 0 0 0 0) := by
  unfold ProductNode1871
  have hp := ProductNode1870Value
  change (ProductNode1866) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1866Value] at hp
  rw [ProductNode1866Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1248188164 0 0 0 0 0 0 0 1248188164 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1871Value
def ProductNode1872 : WideExact := ProductNode1866 ^ 2
theorem ProductNode1872Value : ProductNode1872 = (word 1493027251 0 0 0 0 0 0 0) := by
  unfold ProductNode1872
  have hp := ProductNode1871Value
  change (ProductNode1866) ^ 1 = (word 1248188164 0 0 0 0 0 0 0) at hp
  rw [ProductNode1866Value] at hp
  rw [ProductNode1866Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1248188164 0 0 0 0 0 0 0 1248188164 0 0 0 0 0 0 0 1493027251 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1872Value
def ProductNode1873 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1872
theorem ProductNode1873Value : ProductNode1873 = (word 838570855 0 0 0 0 0 0 0) := by
  unfold ProductNode1873
  rw [ProductNode1872Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1493027251 0 0 0 0 0 0 0 838570855 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1873Value
def ProductNode1874 : WideExact := ProductNode1873 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1874Value : ProductNode1874 = (word 838570854 0 0 0 0 0 0 0) := by
  unfold ProductNode1874
  rw [ProductNode1873Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 838570854 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 838570855 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1874Value
end AspisRefine.PinnedArithmetic
