import AspisPinnedProductChunk33
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1
attribute [local irreducible] word
def ProductNode2550 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2549
theorem ProductNode2550Value : ProductNode2550 = (word 324631224 1562440252 627379340 1173094102 0 0 0 0) := by
  unfold ProductNode2550
  rw [ProductNode2549Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 324631223 1562440252 627379340 1173094102 0 0 0 0 324631224 1562440252 627379340 1173094102 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2550Value
def ProductNode2551 : WideExact := ProductNode2547 ^ 0
theorem ProductNode2551Value : ProductNode2551 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2551
  rw [ProductNode2547Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2551Value
def ProductNode2552 : WideExact := ProductNode2547 ^ 1
theorem ProductNode2552Value : ProductNode2552 = (word 812126137 0 0 0 0 0 0 0) := by
  unfold ProductNode2552
  have hp := ProductNode2551Value
  change (ProductNode2547) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2547Value] at hp
  rw [ProductNode2547Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 812126137 0 0 0 0 0 0 0 812126137 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2552Value
def ProductNode2553 : WideExact := ProductNode2547 ^ 2
theorem ProductNode2553Value : ProductNode2553 = (word 966104085 0 0 0 0 0 0 0) := by
  unfold ProductNode2553
  have hp := ProductNode2552Value
  change (ProductNode2547) ^ 1 = (word 812126137 0 0 0 0 0 0 0) at hp
  rw [ProductNode2547Value] at hp
  rw [ProductNode2547Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 812126137 0 0 0 0 0 0 0 812126137 0 0 0 0 0 0 0 966104085 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2553Value
def ProductNode2554 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2553
theorem ProductNode2554Value : ProductNode2554 = (word 1932208170 0 0 0 0 0 0 0) := by
  unfold ProductNode2554
  rw [ProductNode2553Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 966104085 0 0 0 0 0 0 0 1932208170 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2554Value
def ProductNode2555 : WideExact := ProductNode2554 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2555Value : ProductNode2555 = (word 1932208169 0 0 0 0 0 0 0) := by
  unfold ProductNode2555
  rw [ProductNode2554Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1932208169 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1932208170 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2555Value
def ProductNode2556 : WideExact := ProductNode2555 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2556Value : ProductNode2556 = (word 1932208168 0 0 0 0 0 0 0) := by
  unfold ProductNode2556
  rw [ProductNode2555Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1932208168 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1932208169 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2556Value
def ProductNode2557 : WideExact := (LiteralOpeningView.eK Final05Point) * ProductNode2556
theorem ProductNode2557Value : ProductNode2557 = (word 966615817 239663831 182667074 1444771685 0 0 0 0) := by
  unfold ProductNode2557
  rw [show (LiteralOpeningView.eK Final05Point) = (word 639854340 1505613629 721457992 715650501 0 0 0 0) from rfl]
  rw [ProductNode2556Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 1932208168 0 0 0 0 0 0 0 966615817 239663831 182667074 1444771685 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2557Value
def ProductNode2558 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2557
theorem ProductNode2558Value : ProductNode2558 = (word 966615818 239663831 182667074 1444771685 0 0 0 0) := by
  unfold ProductNode2558
  rw [ProductNode2557Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 966615817 239663831 182667074 1444771685 0 0 0 0 966615818 239663831 182667074 1444771685 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2558Value
def ProductNode2559 : WideExact := ProductNode2555 ^ 0
theorem ProductNode2559Value : ProductNode2559 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2559
  rw [ProductNode2555Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2559Value
def ProductNode2560 : WideExact := ProductNode2555 ^ 1
theorem ProductNode2560Value : ProductNode2560 = (word 1932208169 0 0 0 0 0 0 0) := by
  unfold ProductNode2560
  have hp := ProductNode2559Value
  change (ProductNode2555) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2555Value] at hp
  rw [ProductNode2555Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1932208169 0 0 0 0 0 0 0 1932208169 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2560Value
def ProductNode2561 : WideExact := ProductNode2555 ^ 2
theorem ProductNode2561Value : ProductNode2561 = (word 1102213448 0 0 0 0 0 0 0) := by
  unfold ProductNode2561
  have hp := ProductNode2560Value
  change (ProductNode2555) ^ 1 = (word 1932208169 0 0 0 0 0 0 0) at hp
  rw [ProductNode2555Value] at hp
  rw [ProductNode2555Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1932208169 0 0 0 0 0 0 0 1932208169 0 0 0 0 0 0 0 1102213448 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2561Value
def ProductNode2562 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2561
theorem ProductNode2562Value : ProductNode2562 = (word 56943249 0 0 0 0 0 0 0) := by
  unfold ProductNode2562
  rw [ProductNode2561Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1102213448 0 0 0 0 0 0 0 56943249 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2562Value
def ProductNode2563 : WideExact := ProductNode2562 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2563Value : ProductNode2563 = (word 56943248 0 0 0 0 0 0 0) := by
  unfold ProductNode2563
  rw [ProductNode2562Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 56943248 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 56943249 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2563Value
def ProductNode2564 : WideExact := ProductNode2558 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode2564Value : ProductNode2564 = (word 966615818 239663831 182667074 1444771685 0 0 0 0) := by
  unfold ProductNode2564
  rw [ProductNode2558Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode2564Value
def ProductNode2565 : WideExact := ProductNode2550 * ProductNode2564
theorem ProductNode2565Value : ProductNode2565 = (word 1142098991 1853321621 1263200329 640218243 0 0 0 0) := by
  unfold ProductNode2565
  rw [ProductNode2550Value,ProductNode2564Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 324631224 1562440252 627379340 1173094102 0 0 0 0 966615818 239663831 182667074 1444771685 0 0 0 0 1142098991 1853321621 1263200329 640218243 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2565Value
def ProductNode2566 : WideExact := ProductNode2542 * ProductNode2565
theorem ProductNode2566Value : ProductNode2566 = (word 1342694719 419721912 228818975 1444170583 0 0 0 0) := by
  unfold ProductNode2566
  rw [ProductNode2542Value,ProductNode2565Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2052283325 1361563381 2002820042 1141536484 0 0 0 0 1142098991 1853321621 1263200329 640218243 0 0 0 0 1342694719 419721912 228818975 1444170583 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2566Value
def ProductNode2567 : WideExact := ProductNode2534 * ProductNode2566
theorem ProductNode2567Value : ProductNode2567 = (word 1605940510 546503917 2045984327 1007693498 0 0 0 0) := by
  unfold ProductNode2567
  rw [ProductNode2534Value,ProductNode2566Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1929817605 975042621 383692733 1379832778 0 0 0 0 1342694719 419721912 228818975 1444170583 0 0 0 0 1605940510 546503917 2045984327 1007693498 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2567Value
def ProductNode2568 : WideExact := ProductNode2526 * ProductNode2567
theorem ProductNode2568Value : ProductNode2568 = (word 342925153 1826930168 1561700367 1633437416 0 0 0 0) := by
  unfold ProductNode2568
  rw [ProductNode2526Value,ProductNode2567Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1217999070 1051700670 1753710908 38861944 0 0 0 0 1605940510 546503917 2045984327 1007693498 0 0 0 0 342925153 1826930168 1561700367 1633437416 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2568Value
def ProductNode2569 : WideExact := ProductNode2518 * ProductNode2568
theorem ProductNode2569Value : ProductNode2569 = (word 286811150 324037325 2041434489 1422657174 0 0 0 0) := by
  unfold ProductNode2569
  rw [ProductNode2518Value,ProductNode2568Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1890046737 305372416 213750136 955977412 0 0 0 0 342925153 1826930168 1561700367 1633437416 0 0 0 0 286811150 324037325 2041434489 1422657174 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2569Value
def ProductNode2570 : WideExact := (word 968222885 0 0 0 0 0 0 0) ^ 0
theorem ProductNode2570Value : ProductNode2570 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2570
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2570Value
def ProductNode2571 : WideExact := (word 968222885 0 0 0 0 0 0 0) ^ 1
theorem ProductNode2571Value : ProductNode2571 = (word 968222885 0 0 0 0 0 0 0) := by
  unfold ProductNode2571
  have hp := ProductNode2570Value
  change ((word 968222885 0 0 0 0 0 0 0)) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 968222885 0 0 0 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 968222885 0 0 0 0 0 0 0 968222885 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2571Value
def ProductNode2572 : WideExact := (word 968222885 0 0 0 0 0 0 0) ^ 2
theorem ProductNode2572Value : ProductNode2572 = (word 1623359505 0 0 0 0 0 0 0) := by
  unfold ProductNode2572
  have hp := ProductNode2571Value
  change ((word 968222885 0 0 0 0 0 0 0)) ^ 1 = (word 968222885 0 0 0 0 0 0 0) at hp
  change (word 968222885 0 0 0 0 0 0 0) ^ 1 = (word 968222885 0 0 0 0 0 0 0) at hp
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 968222885 0 0 0 0 0 0 0 968222885 0 0 0 0 0 0 0 1623359505 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2572Value
def ProductNode2573 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2572
theorem ProductNode2573Value : ProductNode2573 = (word 1099235363 0 0 0 0 0 0 0) := by
  unfold ProductNode2573
  rw [ProductNode2572Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1623359505 0 0 0 0 0 0 0 1099235363 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2573Value
def ProductNode2574 : WideExact := ProductNode2573 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2574Value : ProductNode2574 = (word 1099235362 0 0 0 0 0 0 0) := by
  unfold ProductNode2574
  rw [ProductNode2573Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1099235362 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1099235363 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2574Value
def ProductNode2575 : WideExact := ProductNode2574 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2575Value : ProductNode2575 = (word 1099235361 0 0 0 0 0 0 0) := by
  unfold ProductNode2575
  rw [ProductNode2574Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1099235361 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1099235362 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2575Value
def ProductNode2576 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode2575
theorem ProductNode2576Value : ProductNode2576 = (word 927647617 2048597742 265154722 480001457 0 0 0 0) := by
  unfold ProductNode2576
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode2575Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 1099235361 0 0 0 0 0 0 0 927647617 2048597742 265154722 480001457 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2576Value
def ProductNode2577 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2576
theorem ProductNode2577Value : ProductNode2577 = (word 927647618 2048597742 265154722 480001457 0 0 0 0) := by
  unfold ProductNode2577
  rw [ProductNode2576Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 927647617 2048597742 265154722 480001457 0 0 0 0 927647618 2048597742 265154722 480001457 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2577Value
def ProductNode2578 : WideExact := ProductNode2574 ^ 0
theorem ProductNode2578Value : ProductNode2578 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2578
  rw [ProductNode2574Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2578Value
def ProductNode2579 : WideExact := ProductNode2574 ^ 1
theorem ProductNode2579Value : ProductNode2579 = (word 1099235362 0 0 0 0 0 0 0) := by
  unfold ProductNode2579
  have hp := ProductNode2578Value
  change (ProductNode2574) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2574Value] at hp
  rw [ProductNode2574Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1099235362 0 0 0 0 0 0 0 1099235362 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2579Value
def ProductNode2580 : WideExact := ProductNode2574 ^ 2
theorem ProductNode2580Value : ProductNode2580 = (word 148742873 0 0 0 0 0 0 0) := by
  unfold ProductNode2580
  have hp := ProductNode2579Value
  change (ProductNode2574) ^ 1 = (word 1099235362 0 0 0 0 0 0 0) at hp
  rw [ProductNode2574Value] at hp
  rw [ProductNode2574Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1099235362 0 0 0 0 0 0 0 1099235362 0 0 0 0 0 0 0 148742873 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2580Value
def ProductNode2581 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2580
theorem ProductNode2581Value : ProductNode2581 = (word 297485746 0 0 0 0 0 0 0) := by
  unfold ProductNode2581
  rw [ProductNode2580Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 148742873 0 0 0 0 0 0 0 297485746 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2581Value
def ProductNode2582 : WideExact := ProductNode2581 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2582Value : ProductNode2582 = (word 297485745 0 0 0 0 0 0 0) := by
  unfold ProductNode2582
  rw [ProductNode2581Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 297485745 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 297485746 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2582Value
def ProductNode2583 : WideExact := ProductNode2582 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2583Value : ProductNode2583 = (word 297485744 0 0 0 0 0 0 0) := by
  unfold ProductNode2583
  rw [ProductNode2582Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 297485744 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 297485745 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2583Value
def ProductNode2584 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode2583
theorem ProductNode2584Value : ProductNode2584 = (word 1617418664 1652197321 332441930 1716444895 0 0 0 0) := by
  unfold ProductNode2584
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode2583Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 297485744 0 0 0 0 0 0 0 1617418664 1652197321 332441930 1716444895 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2584Value
def ProductNode2585 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2584
theorem ProductNode2585Value : ProductNode2585 = (word 1617418665 1652197321 332441930 1716444895 0 0 0 0) := by
  unfold ProductNode2585
  rw [ProductNode2584Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1617418664 1652197321 332441930 1716444895 0 0 0 0 1617418665 1652197321 332441930 1716444895 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2585Value
def ProductNode2586 : WideExact := ProductNode2582 ^ 0
theorem ProductNode2586Value : ProductNode2586 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2586
  rw [ProductNode2582Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2586Value
def ProductNode2587 : WideExact := ProductNode2582 ^ 1
theorem ProductNode2587Value : ProductNode2587 = (word 297485745 0 0 0 0 0 0 0) := by
  unfold ProductNode2587
  have hp := ProductNode2586Value
  change (ProductNode2582) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2582Value] at hp
  rw [ProductNode2582Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 297485745 0 0 0 0 0 0 0 297485745 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2587Value
def ProductNode2588 : WideExact := ProductNode2582 ^ 2
theorem ProductNode2588Value : ProductNode2588 = (word 1745073377 0 0 0 0 0 0 0) := by
  unfold ProductNode2588
  have hp := ProductNode2587Value
  change (ProductNode2582) ^ 1 = (word 297485745 0 0 0 0 0 0 0) at hp
  rw [ProductNode2582Value] at hp
  rw [ProductNode2582Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 297485745 0 0 0 0 0 0 0 297485745 0 0 0 0 0 0 0 1745073377 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2588Value
def ProductNode2589 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2588
theorem ProductNode2589Value : ProductNode2589 = (word 1342663107 0 0 0 0 0 0 0) := by
  unfold ProductNode2589
  rw [ProductNode2588Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1745073377 0 0 0 0 0 0 0 1342663107 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2589Value
def ProductNode2590 : WideExact := ProductNode2589 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2590Value : ProductNode2590 = (word 1342663106 0 0 0 0 0 0 0) := by
  unfold ProductNode2590
  rw [ProductNode2589Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1342663106 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1342663107 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2590Value
def ProductNode2591 : WideExact := ProductNode2590 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2591Value : ProductNode2591 = (word 1342663105 0 0 0 0 0 0 0) := by
  unfold ProductNode2591
  rw [ProductNode2590Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1342663105 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1342663106 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2591Value
def ProductNode2592 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode2591
theorem ProductNode2592Value : ProductNode2592 = (word 432406227 1759592654 897435494 235398777 0 0 0 0) := by
  unfold ProductNode2592
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode2591Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 1342663105 0 0 0 0 0 0 0 432406227 1759592654 897435494 235398777 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2592Value
def ProductNode2593 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2592
theorem ProductNode2593Value : ProductNode2593 = (word 432406228 1759592654 897435494 235398777 0 0 0 0) := by
  unfold ProductNode2593
  rw [ProductNode2592Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 432406227 1759592654 897435494 235398777 0 0 0 0 432406228 1759592654 897435494 235398777 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2593Value
def ProductNode2594 : WideExact := ProductNode2590 ^ 0
theorem ProductNode2594Value : ProductNode2594 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2594
  rw [ProductNode2590Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2594Value
def ProductNode2595 : WideExact := ProductNode2590 ^ 1
theorem ProductNode2595Value : ProductNode2595 = (word 1342663106 0 0 0 0 0 0 0) := by
  unfold ProductNode2595
  have hp := ProductNode2594Value
  change (ProductNode2590) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2590Value] at hp
  rw [ProductNode2590Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1342663106 0 0 0 0 0 0 0 1342663106 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2595Value
def ProductNode2596 : WideExact := ProductNode2590 ^ 2
theorem ProductNode2596Value : ProductNode2596 = (word 1716911012 0 0 0 0 0 0 0) := by
  unfold ProductNode2596
  have hp := ProductNode2595Value
  change (ProductNode2590) ^ 1 = (word 1342663106 0 0 0 0 0 0 0) at hp
  rw [ProductNode2590Value] at hp
  rw [ProductNode2590Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1342663106 0 0 0 0 0 0 0 1342663106 0 0 0 0 0 0 0 1716911012 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2596Value
def ProductNode2597 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2596
theorem ProductNode2597Value : ProductNode2597 = (word 1286338377 0 0 0 0 0 0 0) := by
  unfold ProductNode2597
  rw [ProductNode2596Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1716911012 0 0 0 0 0 0 0 1286338377 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2597Value
def ProductNode2598 : WideExact := ProductNode2597 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2598Value : ProductNode2598 = (word 1286338376 0 0 0 0 0 0 0) := by
  unfold ProductNode2598
  rw [ProductNode2597Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1286338376 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1286338377 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2598Value
def ProductNode2599 : WideExact := ProductNode2598 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2599Value : ProductNode2599 = (word 1286338375 0 0 0 0 0 0 0) := by
  unfold ProductNode2599
  rw [ProductNode2598Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1286338375 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1286338376 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2599Value
def ProductNode2600 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode2599
theorem ProductNode2600Value : ProductNode2600 = (word 889217100 578902562 1201741343 1728915175 0 0 0 0) := by
  unfold ProductNode2600
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode2599Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 1286338375 0 0 0 0 0 0 0 889217100 578902562 1201741343 1728915175 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2600Value
def ProductNode2601 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2600
theorem ProductNode2601Value : ProductNode2601 = (word 889217101 578902562 1201741343 1728915175 0 0 0 0) := by
  unfold ProductNode2601
  rw [ProductNode2600Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 889217100 578902562 1201741343 1728915175 0 0 0 0 889217101 578902562 1201741343 1728915175 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2601Value
def ProductNode2602 : WideExact := ProductNode2598 ^ 0
theorem ProductNode2602Value : ProductNode2602 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2602
  rw [ProductNode2598Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2602Value
def ProductNode2603 : WideExact := ProductNode2598 ^ 1
theorem ProductNode2603Value : ProductNode2603 = (word 1286338376 0 0 0 0 0 0 0) := by
  unfold ProductNode2603
  have hp := ProductNode2602Value
  change (ProductNode2598) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2598Value] at hp
  rw [ProductNode2598Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1286338376 0 0 0 0 0 0 0 1286338376 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2603Value
def ProductNode2604 : WideExact := ProductNode2598 ^ 2
theorem ProductNode2604Value : ProductNode2604 = (word 922296558 0 0 0 0 0 0 0) := by
  unfold ProductNode2604
  have hp := ProductNode2603Value
  change (ProductNode2598) ^ 1 = (word 1286338376 0 0 0 0 0 0 0) at hp
  rw [ProductNode2598Value] at hp
  rw [ProductNode2598Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1286338376 0 0 0 0 0 0 0 1286338376 0 0 0 0 0 0 0 922296558 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2604Value
def ProductNode2605 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2604
theorem ProductNode2605Value : ProductNode2605 = (word 1844593116 0 0 0 0 0 0 0) := by
  unfold ProductNode2605
  rw [ProductNode2604Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 922296558 0 0 0 0 0 0 0 1844593116 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2605Value
def ProductNode2606 : WideExact := ProductNode2605 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2606Value : ProductNode2606 = (word 1844593115 0 0 0 0 0 0 0) := by
  unfold ProductNode2606
  rw [ProductNode2605Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1844593115 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1844593116 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2606Value
def ProductNode2607 : WideExact := ProductNode2606 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2607Value : ProductNode2607 = (word 1844593114 0 0 0 0 0 0 0) := by
  unfold ProductNode2607
  rw [ProductNode2606Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1844593114 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1844593115 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2607Value
def ProductNode2608 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode2607
theorem ProductNode2608Value : ProductNode2608 = (word 741188492 345195406 2037406200 1922051981 0 0 0 0) := by
  unfold ProductNode2608
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode2607Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 1844593114 0 0 0 0 0 0 0 741188492 345195406 2037406200 1922051981 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2608Value
def ProductNode2609 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2608
theorem ProductNode2609Value : ProductNode2609 = (word 741188493 345195406 2037406200 1922051981 0 0 0 0) := by
  unfold ProductNode2609
  rw [ProductNode2608Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 741188492 345195406 2037406200 1922051981 0 0 0 0 741188493 345195406 2037406200 1922051981 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2609Value
def ProductNode2610 : WideExact := ProductNode2606 ^ 0
theorem ProductNode2610Value : ProductNode2610 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2610
  rw [ProductNode2606Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2610Value
def ProductNode2611 : WideExact := ProductNode2606 ^ 1
theorem ProductNode2611Value : ProductNode2611 = (word 1844593115 0 0 0 0 0 0 0) := by
  unfold ProductNode2611
  have hp := ProductNode2610Value
  change (ProductNode2606) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2606Value] at hp
  rw [ProductNode2606Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1844593115 0 0 0 0 0 0 0 1844593115 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2611Value
def ProductNode2612 : WideExact := ProductNode2606 ^ 2
theorem ProductNode2612Value : ProductNode2612 = (word 1869435907 0 0 0 0 0 0 0) := by
  unfold ProductNode2612
  have hp := ProductNode2611Value
  change (ProductNode2606) ^ 1 = (word 1844593115 0 0 0 0 0 0 0) at hp
  rw [ProductNode2606Value] at hp
  rw [ProductNode2606Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1844593115 0 0 0 0 0 0 0 1844593115 0 0 0 0 0 0 0 1869435907 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2612Value
def ProductNode2613 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2612
theorem ProductNode2613Value : ProductNode2613 = (word 1591388167 0 0 0 0 0 0 0) := by
  unfold ProductNode2613
  rw [ProductNode2612Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1869435907 0 0 0 0 0 0 0 1591388167 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2613Value
def ProductNode2614 : WideExact := ProductNode2613 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2614Value : ProductNode2614 = (word 1591388166 0 0 0 0 0 0 0) := by
  unfold ProductNode2614
  rw [ProductNode2613Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1591388166 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1591388167 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2614Value
def ProductNode2615 : WideExact := ProductNode2614 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2615Value : ProductNode2615 = (word 1591388165 0 0 0 0 0 0 0) := by
  unfold ProductNode2615
  rw [ProductNode2614Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1591388165 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1591388166 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2615Value
def ProductNode2616 : WideExact := (LiteralOpeningView.eK Final05Point) * ProductNode2615
theorem ProductNode2616Value : ProductNode2616 = (word 1207355670 1214772065 853017086 1307528034 0 0 0 0) := by
  unfold ProductNode2616
  rw [show (LiteralOpeningView.eK Final05Point) = (word 639854340 1505613629 721457992 715650501 0 0 0 0) from rfl]
  rw [ProductNode2615Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 1591388165 0 0 0 0 0 0 0 1207355670 1214772065 853017086 1307528034 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2616Value
def ProductNode2617 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2616
theorem ProductNode2617Value : ProductNode2617 = (word 1207355671 1214772065 853017086 1307528034 0 0 0 0) := by
  unfold ProductNode2617
  rw [ProductNode2616Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1207355670 1214772065 853017086 1307528034 0 0 0 0 1207355671 1214772065 853017086 1307528034 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2617Value
def ProductNode2618 : WideExact := ProductNode2614 ^ 0
theorem ProductNode2618Value : ProductNode2618 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2618
  rw [ProductNode2614Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2618Value
def ProductNode2619 : WideExact := ProductNode2614 ^ 1
theorem ProductNode2619Value : ProductNode2619 = (word 1591388166 0 0 0 0 0 0 0) := by
  unfold ProductNode2619
  have hp := ProductNode2618Value
  change (ProductNode2614) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2614Value] at hp
  rw [ProductNode2614Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1591388166 0 0 0 0 0 0 0 1591388166 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2619Value
def ProductNode2620 : WideExact := ProductNode2614 ^ 2
theorem ProductNode2620Value : ProductNode2620 = (word 1187675250 0 0 0 0 0 0 0) := by
  unfold ProductNode2620
  have hp := ProductNode2619Value
  change (ProductNode2614) ^ 1 = (word 1591388166 0 0 0 0 0 0 0) at hp
  rw [ProductNode2614Value] at hp
  rw [ProductNode2614Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1591388166 0 0 0 0 0 0 0 1591388166 0 0 0 0 0 0 0 1187675250 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2620Value
def ProductNode2621 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2620
theorem ProductNode2621Value : ProductNode2621 = (word 227866853 0 0 0 0 0 0 0) := by
  unfold ProductNode2621
  rw [ProductNode2620Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1187675250 0 0 0 0 0 0 0 227866853 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2621Value
def ProductNode2622 : WideExact := ProductNode2621 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2622Value : ProductNode2622 = (word 227866852 0 0 0 0 0 0 0) := by
  unfold ProductNode2622
  rw [ProductNode2621Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 227866852 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 227866853 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2622Value
def ProductNode2623 : WideExact := ProductNode2617 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode2623Value : ProductNode2623 = (word 1207355671 1214772065 853017086 1307528034 0 0 0 0) := by
  unfold ProductNode2623
  rw [ProductNode2617Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode2623Value
def ProductNode2624 : WideExact := ProductNode2609 * ProductNode2623
theorem ProductNode2624Value : ProductNode2624 = (word 674111994 1836522241 338752069 736883130 0 0 0 0) := by
  unfold ProductNode2624
  rw [ProductNode2609Value,ProductNode2623Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 741188493 345195406 2037406200 1922051981 0 0 0 0 1207355671 1214772065 853017086 1307528034 0 0 0 0 674111994 1836522241 338752069 736883130 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2624Value
end AspisRefine.PinnedArithmetic
