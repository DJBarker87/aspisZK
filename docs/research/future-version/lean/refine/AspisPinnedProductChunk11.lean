import AspisPinnedProductChunk10
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1
def ProductNode0825 : WideExact := (TerminalChallenges ⟨17,by omega⟩) + ProductNode0822
theorem ProductNode0825Value : ProductNode0825 = (word 167527720 194019982 80711199 597228222 0 0 0 0) := by
  unfold ProductNode0825
  rw [show (TerminalChallenges ⟨17,by omega⟩) = (word 1756230971 177006750 257661079 406702892 0 0 0 0) from rfl]
  rw [ProductNode0822Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1756230971 177006750 257661079 406702892 0 0 0 0 1 0 0 0 0 0 0 0 558780396 17013232 1970533767 190525330 0 0 0 0 167527720 194019982 80711199 597228222 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0825Value
def ProductNode0826 : WideExact := (TerminalChallenges ⟨17,by omega⟩) * ProductNode0822
theorem ProductNode0826Value : ProductNode0826 = (word 565718985 642976927 21539755 342526256 0 0 0 0) := by
  unfold ProductNode0826
  rw [show (TerminalChallenges ⟨17,by omega⟩) = (word 1756230971 177006750 257661079 406702892 0 0 0 0) from rfl]
  rw [ProductNode0822Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1756230971 177006750 257661079 406702892 0 0 0 0 558780396 17013232 1970533767 190525330 0 0 0 0 565718985 642976927 21539755 342526256 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0826Value
def ProductNode0827 : WideExact := ProductNode0826 + ProductNode0826
theorem ProductNode0827Value : ProductNode0827 = (word 1131437970 1285953854 43079510 685052512 0 0 0 0) := by
  unfold ProductNode0827
  rw [ProductNode0826Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 565718985 642976927 21539755 342526256 0 0 0 0 1 0 0 0 0 0 0 0 565718985 642976927 21539755 342526256 0 0 0 0 1131437970 1285953854 43079510 685052512 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0827Value
def ProductNode0828 : WideExact := ProductNode0825 - ProductNode0827
theorem ProductNode0828Value : ProductNode0828 = (word 1183573397 1055549775 37631689 2059659357 0 0 0 0) := by
  unfold ProductNode0828
  rw [ProductNode0825Value,ProductNode0827Value]
  exact product_sub (word 167527720 194019982 80711199 597228222 0 0 0 0) (word 1131437970 1285953854 43079510 685052512 0 0 0 0) (word 1183573397 1055549775 37631689 2059659357 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1183573397 1055549775 37631689 2059659357 0 0 0 0 1 0 0 0 0 0 0 0 1131437970 1285953854 43079510 685052512 0 0 0 0 167527720 194019982 80711199 597228222 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode0828Value
def ProductNode0829 : WideExact := (TerminalChallenges ⟨16,by omega⟩) + ProductNode0826
theorem ProductNode0829Value : ProductNode0829 = (word 2035510496 1769503365 1366249092 1608952723 0 0 0 0) := by
  unfold ProductNode0829
  rw [show (TerminalChallenges ⟨16,by omega⟩) = (word 1469791511 1126526438 1344709337 1266426467 0 0 0 0) from rfl]
  rw [ProductNode0826Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1469791511 1126526438 1344709337 1266426467 0 0 0 0 1 0 0 0 0 0 0 0 565718985 642976927 21539755 342526256 0 0 0 0 2035510496 1769503365 1366249092 1608952723 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0829Value
def ProductNode0830 : WideExact := (TerminalChallenges ⟨16,by omega⟩) * ProductNode0826
theorem ProductNode0830Value : ProductNode0830 = (word 814414958 1195853903 1476058262 517929525 0 0 0 0) := by
  unfold ProductNode0830
  rw [show (TerminalChallenges ⟨16,by omega⟩) = (word 1469791511 1126526438 1344709337 1266426467 0 0 0 0) from rfl]
  rw [ProductNode0826Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1469791511 1126526438 1344709337 1266426467 0 0 0 0 565718985 642976927 21539755 342526256 0 0 0 0 814414958 1195853903 1476058262 517929525 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0830Value
def ProductNode0831 : WideExact := ProductNode0830 + ProductNode0830
theorem ProductNode0831Value : ProductNode0831 = (word 1628829916 244224159 804632877 1035859050 0 0 0 0) := by
  unfold ProductNode0831
  rw [ProductNode0830Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 814414958 1195853903 1476058262 517929525 0 0 0 0 1 0 0 0 0 0 0 0 814414958 1195853903 1476058262 517929525 0 0 0 0 1628829916 244224159 804632877 1035859050 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0831Value
def ProductNode0832 : WideExact := ProductNode0829 - ProductNode0831
theorem ProductNode0832Value : ProductNode0832 = (word 406680580 1525279206 561616215 573093673 0 0 0 0) := by
  unfold ProductNode0832
  rw [ProductNode0829Value,ProductNode0831Value]
  exact product_sub (word 2035510496 1769503365 1366249092 1608952723 0 0 0 0) (word 1628829916 244224159 804632877 1035859050 0 0 0 0) (word 406680580 1525279206 561616215 573093673 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 406680580 1525279206 561616215 573093673 0 0 0 0 1 0 0 0 0 0 0 0 1628829916 244224159 804632877 1035859050 0 0 0 0 2035510496 1769503365 1366249092 1608952723 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode0832Value
def ProductNode0833 : WideExact := (TerminalChallenges ⟨15,by omega⟩) + ProductNode0830
theorem ProductNode0833Value : ProductNode0833 = (word 178858456 415437459 237024284 1089229476 0 0 0 0) := by
  unfold ProductNode0833
  rw [show (TerminalChallenges ⟨15,by omega⟩) = (word 1511927145 1367067203 908449669 571299951 0 0 0 0) from rfl]
  rw [ProductNode0830Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1511927145 1367067203 908449669 571299951 0 0 0 0 1 0 0 0 0 0 0 0 814414958 1195853903 1476058262 517929525 0 0 0 0 178858456 415437459 237024284 1089229476 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0833Value
def ProductNode0834 : WideExact := (TerminalChallenges ⟨15,by omega⟩) * ProductNode0830
theorem ProductNode0834Value : ProductNode0834 = (word 501059294 557509657 2100320507 1997159009 0 0 0 0) := by
  unfold ProductNode0834
  rw [show (TerminalChallenges ⟨15,by omega⟩) = (word 1511927145 1367067203 908449669 571299951 0 0 0 0) from rfl]
  rw [ProductNode0830Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1511927145 1367067203 908449669 571299951 0 0 0 0 814414958 1195853903 1476058262 517929525 0 0 0 0 501059294 557509657 2100320507 1997159009 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0834Value
def ProductNode0835 : WideExact := ProductNode0834 + ProductNode0834
theorem ProductNode0835Value : ProductNode0835 = (word 1002118588 1115019314 2053157367 1846834371 0 0 0 0) := by
  unfold ProductNode0835
  rw [ProductNode0834Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 501059294 557509657 2100320507 1997159009 0 0 0 0 1 0 0 0 0 0 0 0 501059294 557509657 2100320507 1997159009 0 0 0 0 1002118588 1115019314 2053157367 1846834371 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0835Value
def ProductNode0836 : WideExact := ProductNode0833 - ProductNode0835
theorem ProductNode0836Value : ProductNode0836 = (word 1324223515 1447901792 331350564 1389878752 0 0 0 0) := by
  unfold ProductNode0836
  rw [ProductNode0833Value,ProductNode0835Value]
  exact product_sub (word 178858456 415437459 237024284 1089229476 0 0 0 0) (word 1002118588 1115019314 2053157367 1846834371 0 0 0 0) (word 1324223515 1447901792 331350564 1389878752 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1324223515 1447901792 331350564 1389878752 0 0 0 0 1 0 0 0 0 0 0 0 1002118588 1115019314 2053157367 1846834371 0 0 0 0 178858456 415437459 237024284 1089229476 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode0836Value
def ProductNode0837 : WideExact := (word 1 0 0 0 0 0 0 0) - (TerminalChallenges ⟨18,by omega⟩)
theorem ProductNode0837Value : ProductNode0837 = (word 1675237633 703537917 1532149098 613950632 0 0 0 0) := by
  unfold ProductNode0837
  rw [show (TerminalChallenges ⟨18,by omega⟩) = (word 472246015 1443945730 615334549 1533533015 0 0 0 0) from rfl]
  exact product_sub (word 1 0 0 0 0 0 0 0) (word 472246015 1443945730 615334549 1533533015 0 0 0 0) (word 1675237633 703537917 1532149098 613950632 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1675237633 703537917 1532149098 613950632 0 0 0 0 1 0 0 0 0 0 0 0 472246015 1443945730 615334549 1533533015 0 0 0 0 1 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode0837Value
def ProductNode0838 : WideExact := (word 1 0 0 0 0 0 0 0) - (TerminalChallenges ⟨17,by omega⟩)
theorem ProductNode0838Value : ProductNode0838 = (word 391252677 1970476897 1889822568 1740780755 0 0 0 0) := by
  unfold ProductNode0838
  rw [show (TerminalChallenges ⟨17,by omega⟩) = (word 1756230971 177006750 257661079 406702892 0 0 0 0) from rfl]
  exact product_sub (word 1 0 0 0 0 0 0 0) (word 1756230971 177006750 257661079 406702892 0 0 0 0) (word 391252677 1970476897 1889822568 1740780755 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 391252677 1970476897 1889822568 1740780755 0 0 0 0 1 0 0 0 0 0 0 0 1756230971 177006750 257661079 406702892 0 0 0 0 1 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode0838Value
def ProductNode0839 : WideExact := ProductNode0837 * ProductNode0838
theorem ProductNode0839Value : ProductNode0839 = (word 647154735 1763649908 1676391863 545555996 0 0 0 0) := by
  unfold ProductNode0839
  rw [ProductNode0837Value,ProductNode0838Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1675237633 703537917 1532149098 613950632 0 0 0 0 391252677 1970476897 1889822568 1740780755 0 0 0 0 647154735 1763649908 1676391863 545555996 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0839Value
def ProductNode0840 : WideExact := (TerminalChallenges ⟨18,by omega⟩) * ProductNode0838
theorem ProductNode0840Value : ProductNode0840 = (word 1891581589 206826989 213430705 1195224759 0 0 0 0) := by
  unfold ProductNode0840
  rw [show (TerminalChallenges ⟨18,by omega⟩) = (word 472246015 1443945730 615334549 1533533015 0 0 0 0) from rfl]
  rw [ProductNode0838Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 472246015 1443945730 615334549 1533533015 0 0 0 0 391252677 1970476897 1889822568 1740780755 0 0 0 0 1891581589 206826989 213430705 1195224759 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0840Value
def ProductNode0841 : WideExact := ProductNode0837 * (TerminalChallenges ⟨17,by omega⟩)
theorem ProductNode0841Value : ProductNode0841 = (word 1028082898 1087371656 2003240882 68394636 0 0 0 0) := by
  unfold ProductNode0841
  rw [show (TerminalChallenges ⟨17,by omega⟩) = (word 1756230971 177006750 257661079 406702892 0 0 0 0) from rfl]
  rw [ProductNode0837Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1675237633 703537917 1532149098 613950632 0 0 0 0 1756230971 177006750 257661079 406702892 0 0 0 0 1028082898 1087371656 2003240882 68394636 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0841Value
def ProductNode0842 : WideExact := (TerminalChallenges ⟨18,by omega⟩) * (TerminalChallenges ⟨17,by omega⟩)
theorem ProductNode0842Value : ProductNode0842 = (word 728148073 1237118741 401903844 338308256 0 0 0 0) := by
  unfold ProductNode0842
  rw [show (TerminalChallenges ⟨18,by omega⟩) = (word 472246015 1443945730 615334549 1533533015 0 0 0 0) from rfl]
  rw [show (TerminalChallenges ⟨17,by omega⟩) = (word 1756230971 177006750 257661079 406702892 0 0 0 0) from rfl]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 472246015 1443945730 615334549 1533533015 0 0 0 0 1756230971 177006750 257661079 406702892 0 0 0 0 728148073 1237118741 401903844 338308256 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0842Value
def ProductNode0843 : WideExact := (word 1 0 0 0 0 0 0 0) - (TerminalChallenges ⟨16,by omega⟩)
theorem ProductNode0843Value : ProductNode0843 = (word 677692137 1020957209 802774310 881057180 0 0 0 0) := by
  unfold ProductNode0843
  rw [show (TerminalChallenges ⟨16,by omega⟩) = (word 1469791511 1126526438 1344709337 1266426467 0 0 0 0) from rfl]
  exact product_sub (word 1 0 0 0 0 0 0 0) (word 1469791511 1126526438 1344709337 1266426467 0 0 0 0) (word 677692137 1020957209 802774310 881057180 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 677692137 1020957209 802774310 881057180 0 0 0 0 1 0 0 0 0 0 0 0 1469791511 1126526438 1344709337 1266426467 0 0 0 0 1 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode0843Value
def ProductNode0844 : WideExact := (word 1 0 0 0 0 0 0 0) - (TerminalChallenges ⟨15,by omega⟩)
theorem ProductNode0844Value : ProductNode0844 = (word 635556503 780416444 1239033978 1576183696 0 0 0 0) := by
  unfold ProductNode0844
  rw [show (TerminalChallenges ⟨15,by omega⟩) = (word 1511927145 1367067203 908449669 571299951 0 0 0 0) from rfl]
  exact product_sub (word 1 0 0 0 0 0 0 0) (word 1511927145 1367067203 908449669 571299951 0 0 0 0) (word 635556503 780416444 1239033978 1576183696 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 635556503 780416444 1239033978 1576183696 0 0 0 0 1 0 0 0 0 0 0 0 1511927145 1367067203 908449669 571299951 0 0 0 0 1 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode0844Value
def ProductNode0845 : WideExact := ProductNode0843 * ProductNode0844
theorem ProductNode0845Value : ProductNode0845 = (word 1381120373 849715508 144024418 1664914607 0 0 0 0) := by
  unfold ProductNode0845
  rw [ProductNode0843Value,ProductNode0844Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 677692137 1020957209 802774310 881057180 0 0 0 0 635556503 780416444 1239033978 1576183696 0 0 0 0 1381120373 849715508 144024418 1664914607 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0845Value
def ProductNode0846 : WideExact := (TerminalChallenges ⟨16,by omega⟩) * ProductNode0844
theorem ProductNode0846Value : ProductNode0846 = (word 1401919777 2078184583 1095009560 2058752736 0 0 0 0) := by
  unfold ProductNode0846
  rw [show (TerminalChallenges ⟨16,by omega⟩) = (word 1469791511 1126526438 1344709337 1266426467 0 0 0 0) from rfl]
  rw [ProductNode0844Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1469791511 1126526438 1344709337 1266426467 0 0 0 0 635556503 780416444 1239033978 1576183696 0 0 0 0 1401919777 2078184583 1095009560 2058752736 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0846Value
def ProductNode0847 : WideExact := ProductNode0843 * (TerminalChallenges ⟨15,by omega⟩)
theorem ProductNode0847Value : ProductNode0847 = (word 1444055411 171241701 658749892 1363626220 0 0 0 0) := by
  unfold ProductNode0847
  rw [show (TerminalChallenges ⟨15,by omega⟩) = (word 1511927145 1367067203 908449669 571299951 0 0 0 0) from rfl]
  rw [ProductNode0843Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 677692137 1020957209 802774310 881057180 0 0 0 0 1511927145 1367067203 908449669 571299951 0 0 0 0 1444055411 171241701 658749892 1363626220 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0847Value
def ProductNode0848 : WideExact := (TerminalChallenges ⟨16,by omega⟩) * (TerminalChallenges ⟨15,by omega⟩)
theorem ProductNode0848Value : ProductNode0848 = (word 67871734 1195825502 249699777 1355157378 0 0 0 0) := by
  unfold ProductNode0848
  rw [show (TerminalChallenges ⟨16,by omega⟩) = (word 1469791511 1126526438 1344709337 1266426467 0 0 0 0) from rfl]
  rw [show (TerminalChallenges ⟨15,by omega⟩) = (word 1511927145 1367067203 908449669 571299951 0 0 0 0) from rfl]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1469791511 1126526438 1344709337 1266426467 0 0 0 0 1511927145 1367067203 908449669 571299951 0 0 0 0 67871734 1195825502 249699777 1355157378 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0848Value
def ProductNode0849 : WideExact := (word 1 0 0 0 0 0 0 0) - (TerminalChallenges ⟨20,by omega⟩)
theorem ProductNode0849Value : ProductNode0849 = (word 341526384 2109230157 1607640499 340725179 0 0 0 0) := by
  unfold ProductNode0849
  rw [show (TerminalChallenges ⟨20,by omega⟩) = (word 1805957264 38253490 539843148 1806758468 0 0 0 0) from rfl]
  exact product_sub (word 1 0 0 0 0 0 0 0) (word 1805957264 38253490 539843148 1806758468 0 0 0 0) (word 341526384 2109230157 1607640499 340725179 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 341526384 2109230157 1607640499 340725179 0 0 0 0 1 0 0 0 0 0 0 0 1805957264 38253490 539843148 1806758468 0 0 0 0 1 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode0849Value
def ProductNode0850 : WideExact := (word 1 0 0 0 0 0 0 0) - (TerminalChallenges ⟨19,by omega⟩)
theorem ProductNode0850Value : ProductNode0850 = (word 860104122 808317868 122510828 755496947 0 0 0 0) := by
  unfold ProductNode0850
  rw [show (TerminalChallenges ⟨19,by omega⟩) = (word 1287379526 1339165779 2024972819 1391986700 0 0 0 0) from rfl]
  exact product_sub (word 1 0 0 0 0 0 0 0) (word 1287379526 1339165779 2024972819 1391986700 0 0 0 0) (word 860104122 808317868 122510828 755496947 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 860104122 808317868 122510828 755496947 0 0 0 0 1 0 0 0 0 0 0 0 1287379526 1339165779 2024972819 1391986700 0 0 0 0 1 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode0850Value
def ProductNode0851 : WideExact := ProductNode0849 * ProductNode0850
theorem ProductNode0851Value : ProductNode0851 = (word 1829300013 46523164 995167093 1162972754 0 0 0 0) := by
  unfold ProductNode0851
  rw [ProductNode0849Value,ProductNode0850Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 341526384 2109230157 1607640499 340725179 0 0 0 0 860104122 808317868 122510828 755496947 0 0 0 0 1829300013 46523164 995167093 1162972754 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0851Value
def ProductNode0852 : WideExact := (TerminalChallenges ⟨20,by omega⟩) * ProductNode0850
theorem ProductNode0852Value : ProductNode0852 = (word 1178287756 761794704 1274827382 1740007840 0 0 0 0) := by
  unfold ProductNode0852
  rw [show (TerminalChallenges ⟨20,by omega⟩) = (word 1805957264 38253490 539843148 1806758468 0 0 0 0) from rfl]
  rw [ProductNode0850Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1805957264 38253490 539843148 1806758468 0 0 0 0 860104122 808317868 122510828 755496947 0 0 0 0 1178287756 761794704 1274827382 1740007840 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0852Value
def ProductNode0853 : WideExact := ProductNode0849 * (TerminalChallenges ⟨19,by omega⟩)
theorem ProductNode0853Value : ProductNode0853 = (word 659710018 2062706993 612473406 1325236072 0 0 0 0) := by
  unfold ProductNode0853
  rw [show (TerminalChallenges ⟨19,by omega⟩) = (word 1287379526 1339165779 2024972819 1391986700 0 0 0 0) from rfl]
  rw [ProductNode0849Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 341526384 2109230157 1607640499 340725179 0 0 0 0 1287379526 1339165779 2024972819 1391986700 0 0 0 0 659710018 2062706993 612473406 1325236072 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0853Value
def ProductNode0854 : WideExact := (TerminalChallenges ⟨20,by omega⟩) * (TerminalChallenges ⟨19,by omega⟩)
theorem ProductNode0854Value : ProductNode0854 = (word 627669508 1423942433 1412499413 66750628 0 0 0 0) := by
  unfold ProductNode0854
  rw [show (TerminalChallenges ⟨20,by omega⟩) = (word 1805957264 38253490 539843148 1806758468 0 0 0 0) from rfl]
  rw [show (TerminalChallenges ⟨19,by omega⟩) = (word 1287379526 1339165779 2024972819 1391986700 0 0 0 0) from rfl]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1805957264 38253490 539843148 1806758468 0 0 0 0 1287379526 1339165779 2024972819 1391986700 0 0 0 0 627669508 1423942433 1412499413 66750628 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0854Value
def ProductNode0855 : WideExact := (word 1 0 0 0 0 0 0 0) - (TerminalChallenges ⟨24,by omega⟩)
theorem ProductNode0855Value : ProductNode0855 = (word 476513294 315199761 62787849 1025436365 0 0 0 0) := by
  unfold ProductNode0855
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_sub (word 1 0 0 0 0 0 0 0) (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) (word 476513294 315199761 62787849 1025436365 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 476513294 315199761 62787849 1025436365 0 0 0 0 1 0 0 0 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 1 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode0855Value
def ProductNode0856 : WideExact := (word 1 0 0 0 0 0 0 0) - (TerminalChallenges ⟨23,by omega⟩)
theorem ProductNode0856Value : ProductNode0856 = (word 862372292 1828747178 2080190621 19874099 0 0 0 0) := by
  unfold ProductNode0856
  rw [show (TerminalChallenges ⟨23,by omega⟩) = (word 1285111356 318736469 67293026 2127609548 0 0 0 0) from rfl]
  exact product_sub (word 1 0 0 0 0 0 0 0) (word 1285111356 318736469 67293026 2127609548 0 0 0 0) (word 862372292 1828747178 2080190621 19874099 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 862372292 1828747178 2080190621 19874099 0 0 0 0 1 0 0 0 0 0 0 0 1285111356 318736469 67293026 2127609548 0 0 0 0 1 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode0856Value
def ProductNode0857 : WideExact := ProductNode0855 * ProductNode0856
theorem ProductNode0857Value : ProductNode0857 = (word 2140081764 2082408603 1069177437 1332722466 0 0 0 0) := by
  unfold ProductNode0857
  rw [ProductNode0855Value,ProductNode0856Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 476513294 315199761 62787849 1025436365 0 0 0 0 862372292 1828747178 2080190621 19874099 0 0 0 0 2140081764 2082408603 1069177437 1332722466 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0857Value
def ProductNode0858 : WideExact := (TerminalChallenges ⟨24,by omega⟩) * ProductNode0856
theorem ProductNode0858Value : ProductNode0858 = (word 869774175 1893822222 1011013184 834635280 0 0 0 0) := by
  unfold ProductNode0858
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  rw [ProductNode0856Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 862372292 1828747178 2080190621 19874099 0 0 0 0 869774175 1893822222 1011013184 834635280 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0858Value
def ProductNode0859 : WideExact := ProductNode0855 * (TerminalChallenges ⟨23,by omega⟩)
theorem ProductNode0859Value : ProductNode0859 = (word 483915177 380274805 1141094059 1840197546 0 0 0 0) := by
  unfold ProductNode0859
  rw [show (TerminalChallenges ⟨23,by omega⟩) = (word 1285111356 318736469 67293026 2127609548 0 0 0 0) from rfl]
  rw [ProductNode0855Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 476513294 315199761 62787849 1025436365 0 0 0 0 1285111356 318736469 67293026 2127609548 0 0 0 0 483915177 380274805 1141094059 1840197546 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0859Value
def ProductNode0860 : WideExact := (TerminalChallenges ⟨24,by omega⟩) * (TerminalChallenges ⟨23,by omega⟩)
theorem ProductNode0860Value : ProductNode0860 = (word 801196179 2085945311 1073682614 287412002 0 0 0 0) := by
  unfold ProductNode0860
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  rw [show (TerminalChallenges ⟨23,by omega⟩) = (word 1285111356 318736469 67293026 2127609548 0 0 0 0) from rfl]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 1285111356 318736469 67293026 2127609548 0 0 0 0 801196179 2085945311 1073682614 287412002 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0860Value
def ProductNode0861 : WideExact := (word 1 0 0 0 0 0 0 0) - (TerminalChallenges ⟨22,by omega⟩)
theorem ProductNode0861Value : ProductNode0861 = (word 667443947 950446420 1311185988 1629507678 0 0 0 0) := by
  unfold ProductNode0861
  rw [show (TerminalChallenges ⟨22,by omega⟩) = (word 1480039701 1197037227 836297659 517975969 0 0 0 0) from rfl]
  exact product_sub (word 1 0 0 0 0 0 0 0) (word 1480039701 1197037227 836297659 517975969 0 0 0 0) (word 667443947 950446420 1311185988 1629507678 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 667443947 950446420 1311185988 1629507678 0 0 0 0 1 0 0 0 0 0 0 0 1480039701 1197037227 836297659 517975969 0 0 0 0 1 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode0861Value
def ProductNode0862 : WideExact := (word 1 0 0 0 0 0 0 0) - (TerminalChallenges ⟨21,by omega⟩)
theorem ProductNode0862Value : ProductNode0862 = (word 2103040540 2117726570 1700721046 2108715515 0 0 0 0) := by
  unfold ProductNode0862
  rw [show (TerminalChallenges ⟨21,by omega⟩) = (word 44443108 29757077 446762601 38768132 0 0 0 0) from rfl]
  exact product_sub (word 1 0 0 0 0 0 0 0) (word 44443108 29757077 446762601 38768132 0 0 0 0) (word 2103040540 2117726570 1700721046 2108715515 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 2103040540 2117726570 1700721046 2108715515 0 0 0 0 1 0 0 0 0 0 0 0 44443108 29757077 446762601 38768132 0 0 0 0 1 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode0862Value
def ProductNode0863 : WideExact := ProductNode0861 * ProductNode0862
theorem ProductNode0863Value : ProductNode0863 = (word 854801233 1403798038 1586782326 156253350 0 0 0 0) := by
  unfold ProductNode0863
  rw [ProductNode0861Value,ProductNode0862Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 667443947 950446420 1311185988 1629507678 0 0 0 0 2103040540 2117726570 1700721046 2108715515 0 0 0 0 854801233 1403798038 1586782326 156253350 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0863Value
def ProductNode0864 : WideExact := (TerminalChallenges ⟨22,by omega⟩) * ProductNode0862
theorem ProductNode0864Value : ProductNode0864 = (word 1248239307 713928532 113938720 1952462165 0 0 0 0) := by
  unfold ProductNode0864
  rw [show (TerminalChallenges ⟨22,by omega⟩) = (word 1480039701 1197037227 836297659 517975969 0 0 0 0) from rfl]
  rw [ProductNode0862Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1480039701 1197037227 836297659 517975969 0 0 0 0 2103040540 2117726570 1700721046 2108715515 0 0 0 0 1248239307 713928532 113938720 1952462165 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0864Value
def ProductNode0865 : WideExact := ProductNode0861 * (TerminalChallenges ⟨21,by omega⟩)
theorem ProductNode0865Value : ProductNode0865 = (word 1960126361 1694132029 1871887309 1473254328 0 0 0 0) := by
  unfold ProductNode0865
  rw [show (TerminalChallenges ⟨21,by omega⟩) = (word 44443108 29757077 446762601 38768132 0 0 0 0) from rfl]
  rw [ProductNode0861Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 667443947 950446420 1311185988 1629507678 0 0 0 0 44443108 29757077 446762601 38768132 0 0 0 0 1960126361 1694132029 1871887309 1473254328 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0865Value
def ProductNode0866 : WideExact := (TerminalChallenges ⟨22,by omega⟩) * (TerminalChallenges ⟨21,by omega⟩)
theorem ProductNode0866Value : ProductNode0866 = (word 231800394 483108695 722358939 712997451 0 0 0 0) := by
  unfold ProductNode0866
  rw [show (TerminalChallenges ⟨22,by omega⟩) = (word 1480039701 1197037227 836297659 517975969 0 0 0 0) from rfl]
  rw [show (TerminalChallenges ⟨21,by omega⟩) = (word 44443108 29757077 446762601 38768132 0 0 0 0) from rfl]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1480039701 1197037227 836297659 517975969 0 0 0 0 44443108 29757077 446762601 38768132 0 0 0 0 231800394 483108695 722358939 712997451 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0866Value
def ProductNode0867 : WideExact := ProductNode0839 * ProductNode0757
theorem ProductNode0867Value : ProductNode0867 = (word 647154735 1763649908 1676391863 545555996 0 0 0 0) := by
  unfold ProductNode0867
  rw [ProductNode0839Value,ProductNode0757Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode0867Value
def ProductNode0868 : WideExact := ProductNode0840 * ProductNode0761
theorem ProductNode0868Value : ProductNode0868 = (word 735683596 1074608413 767048257 2094484188 463843480 954093844 1374922120 1790601435) := by
  unfold ProductNode0868
  rw [ProductNode0840Value,ProductNode0761Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1891581589 206826989 213430705 1195224759 0 0 0 0 1334999239 990956020 1916508451 1378833822 678269772 363014294 1614212385 1347683965 735683596 1074608413 767048257 2094484188 463843480 954093844 1374922120 1790601435
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0868Value
def ProductNode0869 : WideExact := ProductNode0841 * ProductNode0760
theorem ProductNode0869Value : ProductNode0869 = (word 588458017 1727686036 686461968 1753000054 15038954 1163791924 1826684745 260295234) := by
  unfold ProductNode0869
  rw [ProductNode0841Value,ProductNode0760Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1028082898 1087371656 2003240882 68394636 0 0 0 0 1744674869 445774812 204632107 744441728 1542353363 357997795 565234927 253761519 588458017 1727686036 686461968 1753000054 15038954 1163791924 1826684745 260295234
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0869Value
def ProductNode0870 : WideExact := ProductNode0842 * ProductNode0759
theorem ProductNode0870Value : ProductNode0870 = (word 384563865 885940968 1492646220 807140752 759814404 1354927529 867079571 1617299973) := by
  unfold ProductNode0870
  rw [ProductNode0842Value,ProductNode0759Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 728148073 1237118741 401903844 338308256 0 0 0 0 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953 384563865 885940968 1492646220 807140752 759814404 1354927529 867079571 1617299973
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0870Value
def ProductNode0871 : WideExact := ProductNode0870 + (word 0 0 0 0 0 0 0 0)
theorem ProductNode0871Value : ProductNode0871 = (word 384563865 885940968 1492646220 807140752 759814404 1354927529 867079571 1617299973) := by
  unfold ProductNode0871
  rw [ProductNode0870Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0871Value
def ProductNode0872 : WideExact := ProductNode0869 + ProductNode0871
theorem ProductNode0872Value : ProductNode0872 = (word 973021882 466143357 31624541 412657159 774853358 371235806 546280669 1877595207) := by
  unfold ProductNode0872
  rw [ProductNode0869Value,ProductNode0871Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 588458017 1727686036 686461968 1753000054 15038954 1163791924 1826684745 260295234 1 0 0 0 0 0 0 0 384563865 885940968 1492646220 807140752 759814404 1354927529 867079571 1617299973 973021882 466143357 31624541 412657159 774853358 371235806 546280669 1877595207
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0872Value
def ProductNode0873 : WideExact := ProductNode0868 + ProductNode0872
theorem ProductNode0873Value : ProductNode0873 = (word 1708705478 1540751770 798672798 359657700 1238696838 1325329650 1921202789 1520712995) := by
  unfold ProductNode0873
  rw [ProductNode0868Value,ProductNode0872Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 735683596 1074608413 767048257 2094484188 463843480 954093844 1374922120 1790601435 1 0 0 0 0 0 0 0 973021882 466143357 31624541 412657159 774853358 371235806 546280669 1877595207 1708705478 1540751770 798672798 359657700 1238696838 1325329650 1921202789 1520712995
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0873Value
def ProductNode0874 : WideExact := ProductNode0867 + ProductNode0873
theorem ProductNode0874Value : ProductNode0874 = (word 208376566 1156918031 327581014 905213696 1238696838 1325329650 1921202789 1520712995) := by
  unfold ProductNode0874
  rw [ProductNode0867Value,ProductNode0873Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 647154735 1763649908 1676391863 545555996 0 0 0 0 1 0 0 0 0 0 0 0 1708705478 1540751770 798672798 359657700 1238696838 1325329650 1921202789 1520712995 208376566 1156918031 327581014 905213696 1238696838 1325329650 1921202789 1520712995
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0874Value
def ProductNode0875 : WideExact := (AspisR1.RoundPairing.quarter) * ProductNode0874
theorem ProductNode0875Value : ProductNode0875 = (word 1125835965 1899842243 1155637077 226303424 1383416033 1405074236 1017171609 1990790984) := by
  unfold ProductNode0875
  rw [QuarterValue,ProductNode0874Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 536870912 0 0 0 0 0 0 0 208376566 1156918031 327581014 905213696 1238696838 1325329650 1921202789 1520712995 1125835965 1899842243 1155637077 226303424 1383416033 1405074236 1017171609 1990790984
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0875Value
def ProductNode0876 : WideExact := ProductNode0845 * ProductNode0756
theorem ProductNode0876Value : ProductNode0876 = (word 1381120373 849715508 144024418 1664914607 0 0 0 0) := by
  unfold ProductNode0876
  rw [ProductNode0845Value,ProductNode0756Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode0876Value
def ProductNode0877 : WideExact := ProductNode0846 * ProductNode0772
theorem ProductNode0877Value : ProductNode0877 = (word 2005085286 1968075963 1085790659 632610901 776161098 1894074044 2087300510 969709655) := by
  unfold ProductNode0877
  rw [ProductNode0846Value,ProductNode0772Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1401919777 2078184583 1095009560 2058752736 0 0 0 0 2103074765 657664764 381191683 1347250857 1958677363 554968847 1616593492 33084383 2005085286 1968075963 1085790659 632610901 776161098 1894074044 2087300510 969709655
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0877Value
def ProductNode0878 : WideExact := ProductNode0847 * ProductNode0771
theorem ProductNode0878Value : ProductNode0878 = (word 13145804 1043829872 1339795540 1367431186 1190582818 1418228995 1709868370 1484334174) := by
  unfold ProductNode0878
  rw [ProductNode0847Value,ProductNode0771Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1444055411 171241701 658749892 1363626220 0 0 0 0 1355025309 1052374735 1869845368 294929944 454033891 71678263 353522050 972338466 13145804 1043829872 1339795540 1367431186 1190582818 1418228995 1709868370 1484334174
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0878Value
def ProductNode0879 : WideExact := ProductNode0848 * ProductNode0770
theorem ProductNode0879Value : ProductNode0879 = (word 1990289584 202146052 251502145 2009682256 971210323 1939358562 258815058 1260510545) := by
  unfold ProductNode0879
  rw [ProductNode0848Value,ProductNode0770Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 67871734 1195825502 249699777 1355157378 0 0 0 0 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045 1990289584 202146052 251502145 2009682256 971210323 1939358562 258815058 1260510545
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0879Value
def ProductNode0880 : WideExact := ProductNode0879 + (word 0 0 0 0 0 0 0 0)
theorem ProductNode0880Value : ProductNode0880 = (word 1990289584 202146052 251502145 2009682256 971210323 1939358562 258815058 1260510545) := by
  unfold ProductNode0880
  rw [ProductNode0879Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0880Value
def ProductNode0881 : WideExact := ProductNode0878 + ProductNode0880
theorem ProductNode0881Value : ProductNode0881 = (word 2003435388 1245975924 1591297685 1229629795 14309494 1210103910 1968683428 597361072) := by
  unfold ProductNode0881
  rw [ProductNode0878Value,ProductNode0880Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 13145804 1043829872 1339795540 1367431186 1190582818 1418228995 1709868370 1484334174 1 0 0 0 0 0 0 0 1990289584 202146052 251502145 2009682256 971210323 1939358562 258815058 1260510545 2003435388 1245975924 1591297685 1229629795 14309494 1210103910 1968683428 597361072
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0881Value
def ProductNode0882 : WideExact := ProductNode0877 + ProductNode0881
theorem ProductNode0882Value : ProductNode0882 = (word 1861037027 1066568240 529604697 1862240696 790470592 956694307 1908500291 1567070727) := by
  unfold ProductNode0882
  rw [ProductNode0877Value,ProductNode0881Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 2005085286 1968075963 1085790659 632610901 776161098 1894074044 2087300510 969709655 1 0 0 0 0 0 0 0 2003435388 1245975924 1591297685 1229629795 14309494 1210103910 1968683428 597361072 1861037027 1066568240 529604697 1862240696 790470592 956694307 1908500291 1567070727
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0882Value
def ProductNode0883 : WideExact := ProductNode0876 + ProductNode0882
theorem ProductNode0883Value : ProductNode0883 = (word 1094673753 1916283748 673629115 1379671656 790470592 956694307 1908500291 1567070727) := by
  unfold ProductNode0883
  rw [ProductNode0876Value,ProductNode0882Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1381120373 849715508 144024418 1664914607 0 0 0 0 1 0 0 0 0 0 0 0 1861037027 1066568240 529604697 1862240696 790470592 956694307 1908500291 1567070727 1094673753 1916283748 673629115 1379671656 790470592 956694307 1908500291 1567070727
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0883Value
def ProductNode0884 : WideExact := (AspisR1.RoundPairing.quarter) * ProductNode0883
theorem ProductNode0884Value : ProductNode0884 = (word 810539350 479070937 1779020014 344917914 197617648 1849786312 2087737808 2002380417) := by
  unfold ProductNode0884
  rw [QuarterValue,ProductNode0883Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 536870912 0 0 0 0 0 0 0 1094673753 1916283748 673629115 1379671656 790470592 956694307 1908500291 1567070727 810539350 479070937 1779020014 344917914 197617648 1849786312 2087737808 2002380417
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0884Value
def ProductNode0885 : WideExact := ProductNode0875 * ProductNode0884
theorem ProductNode0885Value : ProductNode0885 = (word 1622056099 810400247 1525423415 710619249 1487010542 274475515 1499385515 2126277812) := by
  unfold ProductNode0885
  rw [ProductNode0875Value,ProductNode0884Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1125835965 1899842243 1155637077 226303424 1383416033 1405074236 1017171609 1990790984 810539350 479070937 1779020014 344917914 197617648 1849786312 2087737808 2002380417 1622056099 810400247 1525423415 710619249 1487010542 274475515 1499385515 2126277812
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0885Value
def ProductNode0886 : WideExact := ProductNode0001 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode0886Value : ProductNode0886 = (word 1111161887 432813162 1589330173 1583790153 0 0 0 0) := by
  unfold ProductNode0886
  rw [ProductNode0001Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode0886Value
def ProductNode0887 : WideExact := ProductNode0000 * ProductNode0886
theorem ProductNode0887Value : ProductNode0887 = (word 1130136217 1408506513 373945108 693745312 0 0 0 0) := by
  unfold ProductNode0887
  rw [ProductNode0000Value,ProductNode0886Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 284789395 150315425 1048048218 1349337991 0 0 0 0 1111161887 432813162 1589330173 1583790153 0 0 0 0 1130136217 1408506513 373945108 693745312 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0887Value
def ProductNode0888 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode0886
theorem ProductNode0888Value : ProductNode0888 = (word 2128509317 1171790296 1215385065 890044841 0 0 0 0) := by
  unfold ProductNode0888
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode0886Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 1111161887 432813162 1589330173 1583790153 0 0 0 0 2128509317 1171790296 1215385065 890044841 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0888Value
def ProductNode0889 : WideExact := (LiteralOpeningView.eK Final01Point) * (word 1 0 0 0 0 0 0 0)
theorem ProductNode0889Value : ProductNode0889 = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) := by
  unfold ProductNode0889
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode0889Value
def ProductNode0890 : WideExact := ProductNode0000 * ProductNode0889
theorem ProductNode0890Value : ProductNode0890 = (word 1302136825 889292559 674103110 655592679 0 0 0 0) := by
  unfold ProductNode0890
  rw [ProductNode0000Value,ProductNode0889Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 284789395 150315425 1048048218 1349337991 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 1302136825 889292559 674103110 655592679 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0890Value
def ProductNode0891 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode0889
theorem ProductNode0891Value : ProductNode0891 = (word 1881668583 825377926 2031534011 2055584462 0 0 0 0) := by
  unfold ProductNode0891
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode0889Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 1881668583 825377926 2031534011 2055584462 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0891Value
def ProductNode0892 : WideExact := ProductNode0887 * ProductNode0851
theorem ProductNode0892Value : ProductNode0892 = (word 1707009251 1627373002 2054006707 1472018336 0 0 0 0) := by
  unfold ProductNode0892
  rw [ProductNode0887Value,ProductNode0851Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1130136217 1408506513 373945108 693745312 0 0 0 0 1829300013 46523164 995167093 1162972754 0 0 0 0 1707009251 1627373002 2054006707 1472018336 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0892Value
def ProductNode0893 : WideExact := ProductNode0888 * ProductNode0852
theorem ProductNode0893Value : ProductNode0893 = (word 2103385798 1575539963 440809501 230578489 0 0 0 0) := by
  unfold ProductNode0893
  rw [ProductNode0888Value,ProductNode0852Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2128509317 1171790296 1215385065 890044841 0 0 0 0 1178287756 761794704 1274827382 1740007840 0 0 0 0 2103385798 1575539963 440809501 230578489 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0893Value
def ProductNode0894 : WideExact := ProductNode0890 * ProductNode0853
theorem ProductNode0894Value : ProductNode0894 = (word 1397884115 1849892251 322033171 19566533 0 0 0 0) := by
  unfold ProductNode0894
  rw [ProductNode0890Value,ProductNode0853Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1302136825 889292559 674103110 655592679 0 0 0 0 659710018 2062706993 612473406 1325236072 0 0 0 0 1397884115 1849892251 322033171 19566533 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0894Value
def ProductNode0895 : WideExact := ProductNode0891 * ProductNode0854
theorem ProductNode0895Value : ProductNode0895 = (word 1475951451 1141609025 1964569520 1238633477 0 0 0 0) := by
  unfold ProductNode0895
  rw [ProductNode0891Value,ProductNode0854Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1881668583 825377926 2031534011 2055584462 0 0 0 0 627669508 1423942433 1412499413 66750628 0 0 0 0 1475951451 1141609025 1964569520 1238633477 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0895Value
def ProductNode0896 : WideExact := ProductNode0895 + (word 0 0 0 0 0 0 0 0)
theorem ProductNode0896Value : ProductNode0896 = (word 1475951451 1141609025 1964569520 1238633477 0 0 0 0) := by
  unfold ProductNode0896
  rw [ProductNode0895Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0896Value
def ProductNode0897 : WideExact := ProductNode0894 + ProductNode0896
theorem ProductNode0897Value : ProductNode0897 = (word 726351919 844017629 139119044 1258200010 0 0 0 0) := by
  unfold ProductNode0897
  rw [ProductNode0894Value,ProductNode0896Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1397884115 1849892251 322033171 19566533 0 0 0 0 1 0 0 0 0 0 0 0 1475951451 1141609025 1964569520 1238633477 0 0 0 0 726351919 844017629 139119044 1258200010 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0897Value
def ProductNode0898 : WideExact := ProductNode0893 + ProductNode0897
theorem ProductNode0898Value : ProductNode0898 = (word 682254070 272073945 579928545 1488778499 0 0 0 0) := by
  unfold ProductNode0898
  rw [ProductNode0893Value,ProductNode0897Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 2103385798 1575539963 440809501 230578489 0 0 0 0 1 0 0 0 0 0 0 0 726351919 844017629 139119044 1258200010 0 0 0 0 682254070 272073945 579928545 1488778499 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0898Value
def ProductNode0899 : WideExact := ProductNode0892 + ProductNode0898
theorem ProductNode0899Value : ProductNode0899 = (word 241779674 1899446947 486451605 813313188 0 0 0 0) := by
  unfold ProductNode0899
  rw [ProductNode0892Value,ProductNode0898Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1707009251 1627373002 2054006707 1472018336 0 0 0 0 1 0 0 0 0 0 0 0 682254070 272073945 579928545 1488778499 0 0 0 0 241779674 1899446947 486451605 813313188 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0899Value
end AspisRefine.PinnedArithmetic
