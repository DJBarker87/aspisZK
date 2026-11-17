import AspisPinnedProductChunk22
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1
def ProductNode1725 : WideExact := ProductNode1724 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1725Value : ProductNode1725 = (word 248713653 0 0 0 0 0 0 0) := by
  unfold ProductNode1725
  rw [ProductNode1724Value]
  exact product_sub (word 248713654 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 248713653 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 248713653 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 248713654 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1725Value
def ProductNode1726 : WideExact := ProductNode1720 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode1726Value : ProductNode1726 = (word 716727317 715857135 2014838795 458752343 0 0 0 0) := by
  unfold ProductNode1726
  rw [ProductNode1720Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode1726Value
def ProductNode1727 : WideExact := ProductNode1712 * ProductNode1726
theorem ProductNode1727Value : ProductNode1727 = (word 2060258099 1278527982 1869673422 687389649 0 0 0 0) := by
  unfold ProductNode1727
  rw [ProductNode1712Value,ProductNode1726Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 387080348 388028779 1892860620 229166707 0 0 0 0 716727317 715857135 2014838795 458752343 0 0 0 0 2060258099 1278527982 1869673422 687389649 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1727Value
def ProductNode1728 : WideExact := ProductNode1704 * ProductNode1727
theorem ProductNode1728Value : ProductNode1728 = (word 1144892683 613300186 1776408011 110777750 0 0 0 0) := by
  unfold ProductNode1728
  rw [ProductNode1704Value,ProductNode1727Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 975713385 1993817252 1010787801 2112280233 0 0 0 0 2060258099 1278527982 1869673422 687389649 0 0 0 0 1144892683 613300186 1776408011 110777750 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1728Value
def ProductNode1729 : WideExact := ProductNode1696 * ProductNode1728
theorem ProductNode1729Value : ProductNode1729 = (word 117126951 1047106833 2017515086 184323007 0 0 0 0) := by
  unfold ProductNode1729
  rw [ProductNode1696Value,ProductNode1728Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 570319316 1691780902 798375059 619540933 0 0 0 0 1144892683 613300186 1776408011 110777750 0 0 0 0 117126951 1047106833 2017515086 184323007 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1729Value
def ProductNode1730 : WideExact := ProductNode1688 * ProductNode1729
theorem ProductNode1730Value : ProductNode1730 = (word 24546642 567640239 357847173 2031898100 0 0 0 0) := by
  unfold ProductNode1730
  rw [ProductNode1688Value,ProductNode1729Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1917727411 863592961 224388365 1083691659 0 0 0 0 117126951 1047106833 2017515086 184323007 0 0 0 0 24546642 567640239 357847173 2031898100 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1730Value
def ProductNode1731 : WideExact := ProductNode1680 * ProductNode1730
theorem ProductNode1731Value : ProductNode1731 = (word 1114990220 1095278582 1077548050 1018680185 0 0 0 0) := by
  unfold ProductNode1731
  rw [ProductNode1680Value,ProductNode1730Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 607004962 2111822172 1827262615 160581379 0 0 0 0 24546642 567640239 357847173 2031898100 0 0 0 0 1114990220 1095278582 1077548050 1018680185 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1731Value
def ProductNode1732 : WideExact := (word 1116619393 0 0 0 0 0 0 0) ^ 0
theorem ProductNode1732Value : ProductNode1732 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1732
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1732Value
def ProductNode1733 : WideExact := (word 1116619393 0 0 0 0 0 0 0) ^ 1
theorem ProductNode1733Value : ProductNode1733 = (word 1116619393 0 0 0 0 0 0 0) := by
  unfold ProductNode1733
  have hp := ProductNode1732Value
  change ((word 1116619393 0 0 0 0 0 0 0)) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 1116619393 0 0 0 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  exact product_power (word 1116619393 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1116619393 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1116619393 0 0 0 0 0 0 0 1116619393 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1733Value
def ProductNode1734 : WideExact := (word 1116619393 0 0 0 0 0 0 0) ^ 2
theorem ProductNode1734Value : ProductNode1734 = (word 2130581425 0 0 0 0 0 0 0) := by
  unfold ProductNode1734
  have hp := ProductNode1733Value
  change ((word 1116619393 0 0 0 0 0 0 0)) ^ 1 = (word 1116619393 0 0 0 0 0 0 0) at hp
  change (word 1116619393 0 0 0 0 0 0 0) ^ 1 = (word 1116619393 0 0 0 0 0 0 0) at hp
  exact product_power (word 1116619393 0 0 0 0 0 0 0) (word 1116619393 0 0 0 0 0 0 0) (word 2130581425 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1116619393 0 0 0 0 0 0 0 1116619393 0 0 0 0 0 0 0 2130581425 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1734Value
def ProductNode1735 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1734
theorem ProductNode1735Value : ProductNode1735 = (word 2113679203 0 0 0 0 0 0 0) := by
  unfold ProductNode1735
  rw [ProductNode1734Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 2130581425 0 0 0 0 0 0 0 2113679203 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1735Value
def ProductNode1736 : WideExact := ProductNode1735 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1736Value : ProductNode1736 = (word 2113679202 0 0 0 0 0 0 0) := by
  unfold ProductNode1736
  rw [ProductNode1735Value]
  exact product_sub (word 2113679203 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 2113679202 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 2113679202 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2113679203 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1736Value
def ProductNode1737 : WideExact := ProductNode1736 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1737Value : ProductNode1737 = (word 2113679201 0 0 0 0 0 0 0) := by
  unfold ProductNode1737
  rw [ProductNode1736Value]
  exact product_sub (word 2113679202 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 2113679201 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 2113679201 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2113679202 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1737Value
def ProductNode1738 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode1737
theorem ProductNode1738Value : ProductNode1738 = (word 2123664841 1106488384 251293685 1143371780 0 0 0 0) := by
  unfold ProductNode1738
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode1737Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 2113679201 0 0 0 0 0 0 0 2123664841 1106488384 251293685 1143371780 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1738Value
def ProductNode1739 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1738
theorem ProductNode1739Value : ProductNode1739 = (word 2123664842 1106488384 251293685 1143371780 0 0 0 0) := by
  unfold ProductNode1739
  rw [ProductNode1738Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2123664841 1106488384 251293685 1143371780 0 0 0 0 2123664842 1106488384 251293685 1143371780 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1739Value
def ProductNode1740 : WideExact := ProductNode1736 ^ 0
theorem ProductNode1740Value : ProductNode1740 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1740
  rw [ProductNode1736Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1740Value
def ProductNode1741 : WideExact := ProductNode1736 ^ 1
theorem ProductNode1741Value : ProductNode1741 = (word 2113679202 0 0 0 0 0 0 0) := by
  unfold ProductNode1741
  have hp := ProductNode1740Value
  change (ProductNode1736) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1736Value] at hp
  rw [ProductNode1736Value]
  exact product_power (word 2113679202 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 2113679202 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2113679202 0 0 0 0 0 0 0 2113679202 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1741Value
def ProductNode1742 : WideExact := ProductNode1736 ^ 2
theorem ProductNode1742Value : ProductNode1742 = (word 28679915 0 0 0 0 0 0 0) := by
  unfold ProductNode1742
  have hp := ProductNode1741Value
  change (ProductNode1736) ^ 1 = (word 2113679202 0 0 0 0 0 0 0) at hp
  rw [ProductNode1736Value] at hp
  rw [ProductNode1736Value]
  exact product_power (word 2113679202 0 0 0 0 0 0 0) (word 2113679202 0 0 0 0 0 0 0) (word 28679915 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2113679202 0 0 0 0 0 0 0 2113679202 0 0 0 0 0 0 0 28679915 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1742Value
def ProductNode1743 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1742
theorem ProductNode1743Value : ProductNode1743 = (word 57359830 0 0 0 0 0 0 0) := by
  unfold ProductNode1743
  rw [ProductNode1742Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 28679915 0 0 0 0 0 0 0 57359830 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1743Value
def ProductNode1744 : WideExact := ProductNode1743 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1744Value : ProductNode1744 = (word 57359829 0 0 0 0 0 0 0) := by
  unfold ProductNode1744
  rw [ProductNode1743Value]
  exact product_sub (word 57359830 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 57359829 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 57359829 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 57359830 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1744Value
def ProductNode1745 : WideExact := ProductNode1744 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1745Value : ProductNode1745 = (word 57359828 0 0 0 0 0 0 0) := by
  unfold ProductNode1745
  rw [ProductNode1744Value]
  exact product_sub (word 57359829 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 57359828 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 57359828 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 57359829 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1745Value
def ProductNode1746 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode1745
theorem ProductNode1746Value : ProductNode1746 = (word 1556427250 1399386067 1261118379 1962770114 0 0 0 0) := by
  unfold ProductNode1746
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode1745Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 57359828 0 0 0 0 0 0 0 1556427250 1399386067 1261118379 1962770114 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1746Value
def ProductNode1747 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1746
theorem ProductNode1747Value : ProductNode1747 = (word 1556427251 1399386067 1261118379 1962770114 0 0 0 0) := by
  unfold ProductNode1747
  rw [ProductNode1746Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1556427250 1399386067 1261118379 1962770114 0 0 0 0 1556427251 1399386067 1261118379 1962770114 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1747Value
def ProductNode1748 : WideExact := ProductNode1744 ^ 0
theorem ProductNode1748Value : ProductNode1748 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1748
  rw [ProductNode1744Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1748Value
def ProductNode1749 : WideExact := ProductNode1744 ^ 1
theorem ProductNode1749Value : ProductNode1749 = (word 57359829 0 0 0 0 0 0 0) := by
  unfold ProductNode1749
  have hp := ProductNode1748Value
  change (ProductNode1744) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1744Value] at hp
  rw [ProductNode1744Value]
  exact product_power (word 57359829 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 57359829 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 57359829 0 0 0 0 0 0 0 57359829 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1749Value
def ProductNode1750 : WideExact := ProductNode1744 ^ 2
theorem ProductNode1750Value : ProductNode1750 = (word 1024758776 0 0 0 0 0 0 0) := by
  unfold ProductNode1750
  have hp := ProductNode1749Value
  change (ProductNode1744) ^ 1 = (word 57359829 0 0 0 0 0 0 0) at hp
  rw [ProductNode1744Value] at hp
  rw [ProductNode1744Value]
  exact product_power (word 57359829 0 0 0 0 0 0 0) (word 57359829 0 0 0 0 0 0 0) (word 1024758776 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 57359829 0 0 0 0 0 0 0 57359829 0 0 0 0 0 0 0 1024758776 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1750Value
def ProductNode1751 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1750
theorem ProductNode1751Value : ProductNode1751 = (word 2049517552 0 0 0 0 0 0 0) := by
  unfold ProductNode1751
  rw [ProductNode1750Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1024758776 0 0 0 0 0 0 0 2049517552 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1751Value
def ProductNode1752 : WideExact := ProductNode1751 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1752Value : ProductNode1752 = (word 2049517551 0 0 0 0 0 0 0) := by
  unfold ProductNode1752
  rw [ProductNode1751Value]
  exact product_sub (word 2049517552 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 2049517551 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 2049517551 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2049517552 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1752Value
def ProductNode1753 : WideExact := ProductNode1752 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1753Value : ProductNode1753 = (word 2049517550 0 0 0 0 0 0 0) := by
  unfold ProductNode1753
  rw [ProductNode1752Value]
  exact product_sub (word 2049517551 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 2049517550 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 2049517550 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2049517551 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1753Value
def ProductNode1754 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode1753
theorem ProductNode1754Value : ProductNode1754 = (word 462752345 44975326 1749127307 683234428 0 0 0 0) := by
  unfold ProductNode1754
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode1753Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 2049517550 0 0 0 0 0 0 0 462752345 44975326 1749127307 683234428 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1754Value
def ProductNode1755 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1754
theorem ProductNode1755Value : ProductNode1755 = (word 462752346 44975326 1749127307 683234428 0 0 0 0) := by
  unfold ProductNode1755
  rw [ProductNode1754Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 462752345 44975326 1749127307 683234428 0 0 0 0 462752346 44975326 1749127307 683234428 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1755Value
def ProductNode1756 : WideExact := ProductNode1752 ^ 0
theorem ProductNode1756Value : ProductNode1756 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1756
  rw [ProductNode1752Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1756Value
def ProductNode1757 : WideExact := ProductNode1752 ^ 1
theorem ProductNode1757Value : ProductNode1757 = (word 2049517551 0 0 0 0 0 0 0) := by
  unfold ProductNode1757
  have hp := ProductNode1756Value
  change (ProductNode1752) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1752Value] at hp
  rw [ProductNode1752Value]
  exact product_power (word 2049517551 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 2049517551 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2049517551 0 0 0 0 0 0 0 2049517551 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1757Value
def ProductNode1758 : WideExact := ProductNode1752 ^ 2
theorem ProductNode1758Value : ProductNode1758 = (word 291451517 0 0 0 0 0 0 0) := by
  unfold ProductNode1758
  have hp := ProductNode1757Value
  change (ProductNode1752) ^ 1 = (word 2049517551 0 0 0 0 0 0 0) at hp
  rw [ProductNode1752Value] at hp
  rw [ProductNode1752Value]
  exact product_power (word 2049517551 0 0 0 0 0 0 0) (word 2049517551 0 0 0 0 0 0 0) (word 291451517 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2049517551 0 0 0 0 0 0 0 2049517551 0 0 0 0 0 0 0 291451517 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1758Value
def ProductNode1759 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1758
theorem ProductNode1759Value : ProductNode1759 = (word 582903034 0 0 0 0 0 0 0) := by
  unfold ProductNode1759
  rw [ProductNode1758Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 291451517 0 0 0 0 0 0 0 582903034 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1759Value
def ProductNode1760 : WideExact := ProductNode1759 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1760Value : ProductNode1760 = (word 582903033 0 0 0 0 0 0 0) := by
  unfold ProductNode1760
  rw [ProductNode1759Value]
  exact product_sub (word 582903034 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 582903033 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 582903033 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 582903034 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1760Value
def ProductNode1761 : WideExact := ProductNode1760 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1761Value : ProductNode1761 = (word 582903032 0 0 0 0 0 0 0) := by
  unfold ProductNode1761
  rw [ProductNode1760Value]
  exact product_sub (word 582903033 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 582903032 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 582903032 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 582903033 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1761Value
def ProductNode1762 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode1761
theorem ProductNode1762Value : ProductNode1762 = (word 662540424 952802644 2132405893 1533265914 0 0 0 0) := by
  unfold ProductNode1762
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode1761Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 582903032 0 0 0 0 0 0 0 662540424 952802644 2132405893 1533265914 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1762Value
def ProductNode1763 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1762
theorem ProductNode1763Value : ProductNode1763 = (word 662540425 952802644 2132405893 1533265914 0 0 0 0) := by
  unfold ProductNode1763
  rw [ProductNode1762Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 662540424 952802644 2132405893 1533265914 0 0 0 0 662540425 952802644 2132405893 1533265914 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1763Value
def ProductNode1764 : WideExact := ProductNode1760 ^ 0
theorem ProductNode1764Value : ProductNode1764 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1764
  rw [ProductNode1760Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1764Value
def ProductNode1765 : WideExact := ProductNode1760 ^ 1
theorem ProductNode1765Value : ProductNode1765 = (word 582903033 0 0 0 0 0 0 0) := by
  unfold ProductNode1765
  have hp := ProductNode1764Value
  change (ProductNode1760) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1760Value] at hp
  rw [ProductNode1760Value]
  exact product_power (word 582903033 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 582903033 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 582903033 0 0 0 0 0 0 0 582903033 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1765Value
def ProductNode1766 : WideExact := ProductNode1760 ^ 2
theorem ProductNode1766Value : ProductNode1766 = (word 920501001 0 0 0 0 0 0 0) := by
  unfold ProductNode1766
  have hp := ProductNode1765Value
  change (ProductNode1760) ^ 1 = (word 582903033 0 0 0 0 0 0 0) at hp
  rw [ProductNode1760Value] at hp
  rw [ProductNode1760Value]
  exact product_power (word 582903033 0 0 0 0 0 0 0) (word 582903033 0 0 0 0 0 0 0) (word 920501001 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 582903033 0 0 0 0 0 0 0 582903033 0 0 0 0 0 0 0 920501001 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1766Value
def ProductNode1767 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1766
theorem ProductNode1767Value : ProductNode1767 = (word 1841002002 0 0 0 0 0 0 0) := by
  unfold ProductNode1767
  rw [ProductNode1766Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 920501001 0 0 0 0 0 0 0 1841002002 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1767Value
def ProductNode1768 : WideExact := ProductNode1767 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1768Value : ProductNode1768 = (word 1841002001 0 0 0 0 0 0 0) := by
  unfold ProductNode1768
  rw [ProductNode1767Value]
  exact product_sub (word 1841002002 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1841002001 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1841002001 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1841002002 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1768Value
def ProductNode1769 : WideExact := ProductNode1768 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1769Value : ProductNode1769 = (word 1841002000 0 0 0 0 0 0 0) := by
  unfold ProductNode1769
  rw [ProductNode1768Value]
  exact product_sub (word 1841002001 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1841002000 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1841002000 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1841002001 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1769Value
def ProductNode1770 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode1769
theorem ProductNode1770Value : ProductNode1770 = (word 1764520667 1166626616 1478558740 830885722 0 0 0 0) := by
  unfold ProductNode1770
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode1769Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 1841002000 0 0 0 0 0 0 0 1764520667 1166626616 1478558740 830885722 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1770Value
def ProductNode1771 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1770
theorem ProductNode1771Value : ProductNode1771 = (word 1764520668 1166626616 1478558740 830885722 0 0 0 0) := by
  unfold ProductNode1771
  rw [ProductNode1770Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1764520667 1166626616 1478558740 830885722 0 0 0 0 1764520668 1166626616 1478558740 830885722 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1771Value
def ProductNode1772 : WideExact := ProductNode1768 ^ 0
theorem ProductNode1772Value : ProductNode1772 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1772
  rw [ProductNode1768Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1772Value
def ProductNode1773 : WideExact := ProductNode1768 ^ 1
theorem ProductNode1773Value : ProductNode1773 = (word 1841002001 0 0 0 0 0 0 0) := by
  unfold ProductNode1773
  have hp := ProductNode1772Value
  change (ProductNode1768) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1768Value] at hp
  rw [ProductNode1768Value]
  exact product_power (word 1841002001 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1841002001 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1841002001 0 0 0 0 0 0 0 1841002001 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1773Value
def ProductNode1774 : WideExact := ProductNode1768 ^ 2
theorem ProductNode1774Value : ProductNode1774 = (word 190579906 0 0 0 0 0 0 0) := by
  unfold ProductNode1774
  have hp := ProductNode1773Value
  change (ProductNode1768) ^ 1 = (word 1841002001 0 0 0 0 0 0 0) at hp
  rw [ProductNode1768Value] at hp
  rw [ProductNode1768Value]
  exact product_power (word 1841002001 0 0 0 0 0 0 0) (word 1841002001 0 0 0 0 0 0 0) (word 190579906 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1841002001 0 0 0 0 0 0 0 1841002001 0 0 0 0 0 0 0 190579906 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1774Value
def ProductNode1775 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1774
theorem ProductNode1775Value : ProductNode1775 = (word 381159812 0 0 0 0 0 0 0) := by
  unfold ProductNode1775
  rw [ProductNode1774Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 190579906 0 0 0 0 0 0 0 381159812 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1775Value
def ProductNode1776 : WideExact := ProductNode1775 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1776Value : ProductNode1776 = (word 381159811 0 0 0 0 0 0 0) := by
  unfold ProductNode1776
  rw [ProductNode1775Value]
  exact product_sub (word 381159812 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 381159811 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 381159811 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 381159812 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1776Value
def ProductNode1777 : WideExact := ProductNode1776 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1777Value : ProductNode1777 = (word 381159810 0 0 0 0 0 0 0) := by
  unfold ProductNode1777
  rw [ProductNode1776Value]
  exact product_sub (word 381159811 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 381159810 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 381159810 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 381159811 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1777Value
def ProductNode1778 : WideExact := (LiteralOpeningView.eK Final05Point) * ProductNode1777
theorem ProductNode1778Value : ProductNode1778 = (word 104750966 1086200456 1859796965 739831268 0 0 0 0) := by
  unfold ProductNode1778
  rw [show (LiteralOpeningView.eK Final05Point) = (word 639854340 1505613629 721457992 715650501 0 0 0 0) from rfl]
  rw [ProductNode1777Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 381159810 0 0 0 0 0 0 0 104750966 1086200456 1859796965 739831268 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1778Value
def ProductNode1779 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1778
theorem ProductNode1779Value : ProductNode1779 = (word 104750967 1086200456 1859796965 739831268 0 0 0 0) := by
  unfold ProductNode1779
  rw [ProductNode1778Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 104750966 1086200456 1859796965 739831268 0 0 0 0 104750967 1086200456 1859796965 739831268 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1779Value
def ProductNode1780 : WideExact := ProductNode1776 ^ 0
theorem ProductNode1780Value : ProductNode1780 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1780
  rw [ProductNode1776Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1780Value
def ProductNode1781 : WideExact := ProductNode1776 ^ 1
theorem ProductNode1781Value : ProductNode1781 = (word 381159811 0 0 0 0 0 0 0) := by
  unfold ProductNode1781
  have hp := ProductNode1780Value
  change (ProductNode1776) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1776Value] at hp
  rw [ProductNode1776Value]
  exact product_power (word 381159811 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 381159811 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 381159811 0 0 0 0 0 0 0 381159811 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1781Value
def ProductNode1782 : WideExact := ProductNode1776 ^ 2
theorem ProductNode1782Value : ProductNode1782 = (word 884131049 0 0 0 0 0 0 0) := by
  unfold ProductNode1782
  have hp := ProductNode1781Value
  change (ProductNode1776) ^ 1 = (word 381159811 0 0 0 0 0 0 0) at hp
  rw [ProductNode1776Value] at hp
  rw [ProductNode1776Value]
  exact product_power (word 381159811 0 0 0 0 0 0 0) (word 381159811 0 0 0 0 0 0 0) (word 884131049 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 381159811 0 0 0 0 0 0 0 381159811 0 0 0 0 0 0 0 884131049 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1782Value
def ProductNode1783 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1782
theorem ProductNode1783Value : ProductNode1783 = (word 1768262098 0 0 0 0 0 0 0) := by
  unfold ProductNode1783
  rw [ProductNode1782Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 884131049 0 0 0 0 0 0 0 1768262098 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1783Value
def ProductNode1784 : WideExact := ProductNode1783 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1784Value : ProductNode1784 = (word 1768262097 0 0 0 0 0 0 0) := by
  unfold ProductNode1784
  rw [ProductNode1783Value]
  exact product_sub (word 1768262098 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1768262097 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1768262097 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1768262098 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1784Value
def ProductNode1785 : WideExact := ProductNode1779 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode1785Value : ProductNode1785 = (word 104750967 1086200456 1859796965 739831268 0 0 0 0) := by
  unfold ProductNode1785
  rw [ProductNode1779Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode1785Value
def ProductNode1786 : WideExact := ProductNode1771 * ProductNode1785
theorem ProductNode1786Value : ProductNode1786 = (word 418959253 226258660 1163727797 1568292723 0 0 0 0) := by
  unfold ProductNode1786
  rw [ProductNode1771Value,ProductNode1785Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1764520668 1166626616 1478558740 830885722 0 0 0 0 104750967 1086200456 1859796965 739831268 0 0 0 0 418959253 226258660 1163727797 1568292723 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1786Value
def ProductNode1787 : WideExact := ProductNode1763 * ProductNode1786
theorem ProductNode1787Value : ProductNode1787 = (word 1409054470 133167977 1887682936 1283735403 0 0 0 0) := by
  unfold ProductNode1787
  rw [ProductNode1763Value,ProductNode1786Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 662540425 952802644 2132405893 1533265914 0 0 0 0 418959253 226258660 1163727797 1568292723 0 0 0 0 1409054470 133167977 1887682936 1283735403 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1787Value
def ProductNode1788 : WideExact := ProductNode1755 * ProductNode1787
theorem ProductNode1788Value : ProductNode1788 = (word 111922432 518691928 2062436158 999037284 0 0 0 0) := by
  unfold ProductNode1788
  rw [ProductNode1755Value,ProductNode1787Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 462752346 44975326 1749127307 683234428 0 0 0 0 1409054470 133167977 1887682936 1283735403 0 0 0 0 111922432 518691928 2062436158 999037284 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1788Value
def ProductNode1789 : WideExact := ProductNode1747 * ProductNode1788
theorem ProductNode1789Value : ProductNode1789 = (word 671329760 1624734217 2059429489 828255498 0 0 0 0) := by
  unfold ProductNode1789
  rw [ProductNode1747Value,ProductNode1788Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1556427251 1399386067 1261118379 1962770114 0 0 0 0 111922432 518691928 2062436158 999037284 0 0 0 0 671329760 1624734217 2059429489 828255498 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1789Value
def ProductNode1790 : WideExact := ProductNode1739 * ProductNode1789
theorem ProductNode1790Value : ProductNode1790 = (word 602490417 751944443 1595517359 747005318 0 0 0 0) := by
  unfold ProductNode1790
  rw [ProductNode1739Value,ProductNode1789Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2123664842 1106488384 251293685 1143371780 0 0 0 0 671329760 1624734217 2059429489 828255498 0 0 0 0 602490417 751944443 1595517359 747005318 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1790Value
def ProductNode1791 : WideExact := (word 1296707027 0 0 0 0 0 0 0) ^ 0
theorem ProductNode1791Value : ProductNode1791 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1791
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1791Value
def ProductNode1792 : WideExact := (word 1296707027 0 0 0 0 0 0 0) ^ 1
theorem ProductNode1792Value : ProductNode1792 = (word 1296707027 0 0 0 0 0 0 0) := by
  unfold ProductNode1792
  have hp := ProductNode1791Value
  change ((word 1296707027 0 0 0 0 0 0 0)) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 1296707027 0 0 0 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  exact product_power (word 1296707027 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1296707027 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1296707027 0 0 0 0 0 0 0 1296707027 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1792Value
def ProductNode1793 : WideExact := (word 1296707027 0 0 0 0 0 0 0) ^ 2
theorem ProductNode1793Value : ProductNode1793 = (word 584795656 0 0 0 0 0 0 0) := by
  unfold ProductNode1793
  have hp := ProductNode1792Value
  change ((word 1296707027 0 0 0 0 0 0 0)) ^ 1 = (word 1296707027 0 0 0 0 0 0 0) at hp
  change (word 1296707027 0 0 0 0 0 0 0) ^ 1 = (word 1296707027 0 0 0 0 0 0 0) at hp
  exact product_power (word 1296707027 0 0 0 0 0 0 0) (word 1296707027 0 0 0 0 0 0 0) (word 584795656 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1296707027 0 0 0 0 0 0 0 1296707027 0 0 0 0 0 0 0 584795656 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1793Value
def ProductNode1794 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1793
theorem ProductNode1794Value : ProductNode1794 = (word 1169591312 0 0 0 0 0 0 0) := by
  unfold ProductNode1794
  rw [ProductNode1793Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 584795656 0 0 0 0 0 0 0 1169591312 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1794Value
def ProductNode1795 : WideExact := ProductNode1794 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1795Value : ProductNode1795 = (word 1169591311 0 0 0 0 0 0 0) := by
  unfold ProductNode1795
  rw [ProductNode1794Value]
  exact product_sub (word 1169591312 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1169591311 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1169591311 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1169591312 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1795Value
def ProductNode1796 : WideExact := ProductNode1795 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1796Value : ProductNode1796 = (word 1169591310 0 0 0 0 0 0 0) := by
  unfold ProductNode1796
  rw [ProductNode1795Value]
  exact product_sub (word 1169591311 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1169591310 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1169591310 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1169591311 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1796Value
def ProductNode1797 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode1796
theorem ProductNode1797Value : ProductNode1797 = (word 864541165 1540746497 1290127240 1213259994 0 0 0 0) := by
  unfold ProductNode1797
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode1796Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 1169591310 0 0 0 0 0 0 0 864541165 1540746497 1290127240 1213259994 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1797Value
def ProductNode1798 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1797
theorem ProductNode1798Value : ProductNode1798 = (word 864541166 1540746497 1290127240 1213259994 0 0 0 0) := by
  unfold ProductNode1798
  rw [ProductNode1797Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 864541165 1540746497 1290127240 1213259994 0 0 0 0 864541166 1540746497 1290127240 1213259994 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1798Value
def ProductNode1799 : WideExact := ProductNode1795 ^ 0
theorem ProductNode1799Value : ProductNode1799 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1799
  rw [ProductNode1795Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1799Value
end AspisRefine.PinnedArithmetic
