import AspisPinnedProductChunk32
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1
attribute [local irreducible] word
def ProductNode2475 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2474
theorem ProductNode2475Value : ProductNode2475 = (word 992269516 2022106050 826220746 1180507891 0 0 0 0) := by
  unfold ProductNode2475
  rw [ProductNode2474Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 992269515 2022106050 826220746 1180507891 0 0 0 0 992269516 2022106050 826220746 1180507891 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2475Value
def ProductNode2476 : WideExact := ProductNode2472 ^ 0
theorem ProductNode2476Value : ProductNode2476 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2476
  rw [ProductNode2472Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2476Value
def ProductNode2477 : WideExact := ProductNode2472 ^ 1
theorem ProductNode2477Value : ProductNode2477 = (word 450937833 0 0 0 0 0 0 0) := by
  unfold ProductNode2477
  have hp := ProductNode2476Value
  change (ProductNode2472) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2472Value] at hp
  rw [ProductNode2472Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 450937833 0 0 0 0 0 0 0 450937833 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2477Value
def ProductNode2478 : WideExact := ProductNode2472 ^ 2
theorem ProductNode2478Value : ProductNode2478 = (word 1196532822 0 0 0 0 0 0 0) := by
  unfold ProductNode2478
  have hp := ProductNode2477Value
  change (ProductNode2472) ^ 1 = (word 450937833 0 0 0 0 0 0 0) at hp
  rw [ProductNode2472Value] at hp
  rw [ProductNode2472Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 450937833 0 0 0 0 0 0 0 450937833 0 0 0 0 0 0 0 1196532822 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2478Value
def ProductNode2479 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2478
theorem ProductNode2479Value : ProductNode2479 = (word 245581997 0 0 0 0 0 0 0) := by
  unfold ProductNode2479
  rw [ProductNode2478Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1196532822 0 0 0 0 0 0 0 245581997 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2479Value
def ProductNode2480 : WideExact := ProductNode2479 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2480Value : ProductNode2480 = (word 245581996 0 0 0 0 0 0 0) := by
  unfold ProductNode2480
  rw [ProductNode2479Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 245581996 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 245581997 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2480Value
def ProductNode2481 : WideExact := ProductNode2480 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2481Value : ProductNode2481 = (word 245581995 0 0 0 0 0 0 0) := by
  unfold ProductNode2481
  rw [ProductNode2480Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 245581995 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 245581996 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2481Value
def ProductNode2482 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode2481
theorem ProductNode2482Value : ProductNode2482 = (word 663137439 596606992 226809595 517713270 0 0 0 0) := by
  unfold ProductNode2482
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode2481Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 245581995 0 0 0 0 0 0 0 663137439 596606992 226809595 517713270 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2482Value
def ProductNode2483 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2482
theorem ProductNode2483Value : ProductNode2483 = (word 663137440 596606992 226809595 517713270 0 0 0 0) := by
  unfold ProductNode2483
  rw [ProductNode2482Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 663137439 596606992 226809595 517713270 0 0 0 0 663137440 596606992 226809595 517713270 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2483Value
def ProductNode2484 : WideExact := ProductNode2480 ^ 0
theorem ProductNode2484Value : ProductNode2484 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2484
  rw [ProductNode2480Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2484Value
def ProductNode2485 : WideExact := ProductNode2480 ^ 1
theorem ProductNode2485Value : ProductNode2485 = (word 245581996 0 0 0 0 0 0 0) := by
  unfold ProductNode2485
  have hp := ProductNode2484Value
  change (ProductNode2480) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2480Value] at hp
  rw [ProductNode2480Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 245581996 0 0 0 0 0 0 0 245581996 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2485Value
def ProductNode2486 : WideExact := ProductNode2480 ^ 2
theorem ProductNode2486Value : ProductNode2486 = (word 1901444032 0 0 0 0 0 0 0) := by
  unfold ProductNode2486
  have hp := ProductNode2485Value
  change (ProductNode2480) ^ 1 = (word 245581996 0 0 0 0 0 0 0) at hp
  rw [ProductNode2480Value] at hp
  rw [ProductNode2480Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 245581996 0 0 0 0 0 0 0 245581996 0 0 0 0 0 0 0 1901444032 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2486Value
def ProductNode2487 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2486
theorem ProductNode2487Value : ProductNode2487 = (word 1655404417 0 0 0 0 0 0 0) := by
  unfold ProductNode2487
  rw [ProductNode2486Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1901444032 0 0 0 0 0 0 0 1655404417 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2487Value
def ProductNode2488 : WideExact := ProductNode2487 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2488Value : ProductNode2488 = (word 1655404416 0 0 0 0 0 0 0) := by
  unfold ProductNode2488
  rw [ProductNode2487Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1655404416 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1655404417 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2488Value
def ProductNode2489 : WideExact := ProductNode2488 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2489Value : ProductNode2489 = (word 1655404415 0 0 0 0 0 0 0) := by
  unfold ProductNode2489
  rw [ProductNode2488Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1655404415 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1655404416 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2489Value
def ProductNode2490 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode2489
theorem ProductNode2490Value : ProductNode2490 = (word 1211286915 183807428 1463757751 1805246058 0 0 0 0) := by
  unfold ProductNode2490
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode2489Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 1655404415 0 0 0 0 0 0 0 1211286915 183807428 1463757751 1805246058 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2490Value
def ProductNode2491 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2490
theorem ProductNode2491Value : ProductNode2491 = (word 1211286916 183807428 1463757751 1805246058 0 0 0 0) := by
  unfold ProductNode2491
  rw [ProductNode2490Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1211286915 183807428 1463757751 1805246058 0 0 0 0 1211286916 183807428 1463757751 1805246058 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2491Value
def ProductNode2492 : WideExact := ProductNode2488 ^ 0
theorem ProductNode2492Value : ProductNode2492 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2492
  rw [ProductNode2488Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2492Value
def ProductNode2493 : WideExact := ProductNode2488 ^ 1
theorem ProductNode2493Value : ProductNode2493 = (word 1655404416 0 0 0 0 0 0 0) := by
  unfold ProductNode2493
  have hp := ProductNode2492Value
  change (ProductNode2488) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2488Value] at hp
  rw [ProductNode2488Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1655404416 0 0 0 0 0 0 0 1655404416 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2493Value
def ProductNode2494 : WideExact := ProductNode2488 ^ 2
theorem ProductNode2494Value : ProductNode2494 = (word 685225134 0 0 0 0 0 0 0) := by
  unfold ProductNode2494
  have hp := ProductNode2493Value
  change (ProductNode2488) ^ 1 = (word 1655404416 0 0 0 0 0 0 0) at hp
  rw [ProductNode2488Value] at hp
  rw [ProductNode2488Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1655404416 0 0 0 0 0 0 0 1655404416 0 0 0 0 0 0 0 685225134 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2494Value
def ProductNode2495 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2494
theorem ProductNode2495Value : ProductNode2495 = (word 1370450268 0 0 0 0 0 0 0) := by
  unfold ProductNode2495
  rw [ProductNode2494Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 685225134 0 0 0 0 0 0 0 1370450268 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2495Value
def ProductNode2496 : WideExact := ProductNode2495 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2496Value : ProductNode2496 = (word 1370450267 0 0 0 0 0 0 0) := by
  unfold ProductNode2496
  rw [ProductNode2495Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1370450267 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1370450268 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2496Value
def ProductNode2497 : WideExact := ProductNode2496 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2497Value : ProductNode2497 = (word 1370450266 0 0 0 0 0 0 0) := by
  unfold ProductNode2497
  rw [ProductNode2496Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1370450266 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1370450267 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2497Value
def ProductNode2498 : WideExact := (LiteralOpeningView.eK Final05Point) * ProductNode2497
theorem ProductNode2498Value : ProductNode2498 = (word 902137443 318623248 1816500913 1421734534 0 0 0 0) := by
  unfold ProductNode2498
  rw [show (LiteralOpeningView.eK Final05Point) = (word 639854340 1505613629 721457992 715650501 0 0 0 0) from rfl]
  rw [ProductNode2497Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 1370450266 0 0 0 0 0 0 0 902137443 318623248 1816500913 1421734534 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2498Value
def ProductNode2499 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2498
theorem ProductNode2499Value : ProductNode2499 = (word 902137444 318623248 1816500913 1421734534 0 0 0 0) := by
  unfold ProductNode2499
  rw [ProductNode2498Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 902137443 318623248 1816500913 1421734534 0 0 0 0 902137444 318623248 1816500913 1421734534 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2499Value
def ProductNode2500 : WideExact := ProductNode2496 ^ 0
theorem ProductNode2500Value : ProductNode2500 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2500
  rw [ProductNode2496Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2500Value
def ProductNode2501 : WideExact := ProductNode2496 ^ 1
theorem ProductNode2501Value : ProductNode2501 = (word 1370450267 0 0 0 0 0 0 0) := by
  unfold ProductNode2501
  have hp := ProductNode2500Value
  change (ProductNode2496) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2496Value] at hp
  rw [ProductNode2496Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1370450267 0 0 0 0 0 0 0 1370450267 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2501Value
def ProductNode2502 : WideExact := ProductNode2496 ^ 2
theorem ProductNode2502Value : ProductNode2502 = (word 2145826834 0 0 0 0 0 0 0) := by
  unfold ProductNode2502
  have hp := ProductNode2501Value
  change (ProductNode2496) ^ 1 = (word 1370450267 0 0 0 0 0 0 0) at hp
  rw [ProductNode2496Value] at hp
  rw [ProductNode2496Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1370450267 0 0 0 0 0 0 0 1370450267 0 0 0 0 0 0 0 2145826834 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2502Value
def ProductNode2503 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2502
theorem ProductNode2503Value : ProductNode2503 = (word 2144170021 0 0 0 0 0 0 0) := by
  unfold ProductNode2503
  rw [ProductNode2502Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 2145826834 0 0 0 0 0 0 0 2144170021 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2503Value
def ProductNode2504 : WideExact := ProductNode2503 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2504Value : ProductNode2504 = (word 2144170020 0 0 0 0 0 0 0) := by
  unfold ProductNode2504
  rw [ProductNode2503Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 2144170020 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2144170021 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2504Value
def ProductNode2505 : WideExact := ProductNode2499 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode2505Value : ProductNode2505 = (word 902137444 318623248 1816500913 1421734534 0 0 0 0) := by
  unfold ProductNode2505
  rw [ProductNode2499Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode2505Value
def ProductNode2506 : WideExact := ProductNode2491 * ProductNode2505
theorem ProductNode2506Value : ProductNode2506 = (word 1430706464 1880797846 1778350087 797971183 0 0 0 0) := by
  unfold ProductNode2506
  rw [ProductNode2491Value,ProductNode2505Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1211286916 183807428 1463757751 1805246058 0 0 0 0 902137444 318623248 1816500913 1421734534 0 0 0 0 1430706464 1880797846 1778350087 797971183 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2506Value
def ProductNode2507 : WideExact := ProductNode2483 * ProductNode2506
theorem ProductNode2507Value : ProductNode2507 = (word 731111751 1667056827 1621601485 517750854 0 0 0 0) := by
  unfold ProductNode2507
  rw [ProductNode2483Value,ProductNode2506Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 663137440 596606992 226809595 517713270 0 0 0 0 1430706464 1880797846 1778350087 797971183 0 0 0 0 731111751 1667056827 1621601485 517750854 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2507Value
def ProductNode2508 : WideExact := ProductNode2475 * ProductNode2507
theorem ProductNode2508Value : ProductNode2508 = (word 781932198 15158135 1049366884 6777685 0 0 0 0) := by
  unfold ProductNode2508
  rw [ProductNode2475Value,ProductNode2507Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 992269516 2022106050 826220746 1180507891 0 0 0 0 731111751 1667056827 1621601485 517750854 0 0 0 0 781932198 15158135 1049366884 6777685 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2508Value
def ProductNode2509 : WideExact := ProductNode2467 * ProductNode2508
theorem ProductNode2509Value : ProductNode2509 = (word 309812467 1364690792 1493451304 520476854 0 0 0 0) := by
  unfold ProductNode2509
  rw [ProductNode2467Value,ProductNode2508Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1659160715 963101195 1522176693 1973199571 0 0 0 0 781932198 15158135 1049366884 6777685 0 0 0 0 309812467 1364690792 1493451304 520476854 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2509Value
def ProductNode2510 : WideExact := ProductNode2459 * ProductNode2509
theorem ProductNode2510Value : ProductNode2510 = (word 1715911807 348601429 1186236483 1870919263 0 0 0 0) := by
  unfold ProductNode2510
  rw [ProductNode2459Value,ProductNode2509Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1835006305 339246913 1385754270 1481562930 0 0 0 0 309812467 1364690792 1493451304 520476854 0 0 0 0 1715911807 348601429 1186236483 1870919263 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2510Value
def ProductNode2511 : WideExact := (word 875224046 0 0 0 0 0 0 0) ^ 0
theorem ProductNode2511Value : ProductNode2511 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2511
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2511Value
def ProductNode2512 : WideExact := (word 875224046 0 0 0 0 0 0 0) ^ 1
theorem ProductNode2512Value : ProductNode2512 = (word 875224046 0 0 0 0 0 0 0) := by
  unfold ProductNode2512
  have hp := ProductNode2511Value
  change ((word 875224046 0 0 0 0 0 0 0)) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 875224046 0 0 0 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 875224046 0 0 0 0 0 0 0 875224046 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2512Value
def ProductNode2513 : WideExact := (word 875224046 0 0 0 0 0 0 0) ^ 2
theorem ProductNode2513Value : ProductNode2513 = (word 743174735 0 0 0 0 0 0 0) := by
  unfold ProductNode2513
  have hp := ProductNode2512Value
  change ((word 875224046 0 0 0 0 0 0 0)) ^ 1 = (word 875224046 0 0 0 0 0 0 0) at hp
  change (word 875224046 0 0 0 0 0 0 0) ^ 1 = (word 875224046 0 0 0 0 0 0 0) at hp
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 875224046 0 0 0 0 0 0 0 875224046 0 0 0 0 0 0 0 743174735 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2513Value
def ProductNode2514 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2513
theorem ProductNode2514Value : ProductNode2514 = (word 1486349470 0 0 0 0 0 0 0) := by
  unfold ProductNode2514
  rw [ProductNode2513Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 743174735 0 0 0 0 0 0 0 1486349470 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2514Value
def ProductNode2515 : WideExact := ProductNode2514 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2515Value : ProductNode2515 = (word 1486349469 0 0 0 0 0 0 0) := by
  unfold ProductNode2515
  rw [ProductNode2514Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1486349469 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1486349470 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2515Value
def ProductNode2516 : WideExact := ProductNode2515 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2516Value : ProductNode2516 = (word 1486349468 0 0 0 0 0 0 0) := by
  unfold ProductNode2516
  rw [ProductNode2515Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1486349468 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1486349469 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2516Value
def ProductNode2517 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode2516
theorem ProductNode2517Value : ProductNode2517 = (word 1890046736 305372416 213750136 955977412 0 0 0 0) := by
  unfold ProductNode2517
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode2516Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 1486349468 0 0 0 0 0 0 0 1890046736 305372416 213750136 955977412 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2517Value
def ProductNode2518 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2517
theorem ProductNode2518Value : ProductNode2518 = (word 1890046737 305372416 213750136 955977412 0 0 0 0) := by
  unfold ProductNode2518
  rw [ProductNode2517Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1890046736 305372416 213750136 955977412 0 0 0 0 1890046737 305372416 213750136 955977412 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2518Value
def ProductNode2519 : WideExact := ProductNode2515 ^ 0
theorem ProductNode2519Value : ProductNode2519 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2519
  rw [ProductNode2515Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2519Value
def ProductNode2520 : WideExact := ProductNode2515 ^ 1
theorem ProductNode2520Value : ProductNode2520 = (word 1486349469 0 0 0 0 0 0 0) := by
  unfold ProductNode2520
  have hp := ProductNode2519Value
  change (ProductNode2515) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2515Value] at hp
  rw [ProductNode2515Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1486349469 0 0 0 0 0 0 0 1486349469 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2520Value
def ProductNode2521 : WideExact := ProductNode2515 ^ 2
theorem ProductNode2521Value : ProductNode2521 = (word 716150496 0 0 0 0 0 0 0) := by
  unfold ProductNode2521
  have hp := ProductNode2520Value
  change (ProductNode2515) ^ 1 = (word 1486349469 0 0 0 0 0 0 0) at hp
  rw [ProductNode2515Value] at hp
  rw [ProductNode2515Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1486349469 0 0 0 0 0 0 0 1486349469 0 0 0 0 0 0 0 716150496 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2521Value
def ProductNode2522 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2521
theorem ProductNode2522Value : ProductNode2522 = (word 1432300992 0 0 0 0 0 0 0) := by
  unfold ProductNode2522
  rw [ProductNode2521Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 716150496 0 0 0 0 0 0 0 1432300992 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2522Value
def ProductNode2523 : WideExact := ProductNode2522 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2523Value : ProductNode2523 = (word 1432300991 0 0 0 0 0 0 0) := by
  unfold ProductNode2523
  rw [ProductNode2522Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1432300991 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1432300992 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2523Value
def ProductNode2524 : WideExact := ProductNode2523 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2524Value : ProductNode2524 = (word 1432300990 0 0 0 0 0 0 0) := by
  unfold ProductNode2524
  rw [ProductNode2523Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1432300990 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1432300991 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2524Value
def ProductNode2525 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode2524
theorem ProductNode2525Value : ProductNode2525 = (word 1217999069 1051700670 1753710908 38861944 0 0 0 0) := by
  unfold ProductNode2525
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode2524Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 1432300990 0 0 0 0 0 0 0 1217999069 1051700670 1753710908 38861944 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2525Value
def ProductNode2526 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2525
theorem ProductNode2526Value : ProductNode2526 = (word 1217999070 1051700670 1753710908 38861944 0 0 0 0) := by
  unfold ProductNode2526
  rw [ProductNode2525Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1217999069 1051700670 1753710908 38861944 0 0 0 0 1217999070 1051700670 1753710908 38861944 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2526Value
def ProductNode2527 : WideExact := ProductNode2523 ^ 0
theorem ProductNode2527Value : ProductNode2527 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2527
  rw [ProductNode2523Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2527Value
def ProductNode2528 : WideExact := ProductNode2523 ^ 1
theorem ProductNode2528Value : ProductNode2528 = (word 1432300991 0 0 0 0 0 0 0) := by
  unfold ProductNode2528
  have hp := ProductNode2527Value
  change (ProductNode2523) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2523Value] at hp
  rw [ProductNode2523Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1432300991 0 0 0 0 0 0 0 1432300991 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2528Value
def ProductNode2529 : WideExact := ProductNode2523 ^ 2
theorem ProductNode2529Value : ProductNode2529 = (word 182412297 0 0 0 0 0 0 0) := by
  unfold ProductNode2529
  have hp := ProductNode2528Value
  change (ProductNode2523) ^ 1 = (word 1432300991 0 0 0 0 0 0 0) at hp
  rw [ProductNode2523Value] at hp
  rw [ProductNode2523Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1432300991 0 0 0 0 0 0 0 1432300991 0 0 0 0 0 0 0 182412297 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2529Value
def ProductNode2530 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2529
theorem ProductNode2530Value : ProductNode2530 = (word 364824594 0 0 0 0 0 0 0) := by
  unfold ProductNode2530
  rw [ProductNode2529Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 182412297 0 0 0 0 0 0 0 364824594 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2530Value
def ProductNode2531 : WideExact := ProductNode2530 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2531Value : ProductNode2531 = (word 364824593 0 0 0 0 0 0 0) := by
  unfold ProductNode2531
  rw [ProductNode2530Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 364824593 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 364824594 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2531Value
def ProductNode2532 : WideExact := ProductNode2531 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2532Value : ProductNode2532 = (word 364824592 0 0 0 0 0 0 0) := by
  unfold ProductNode2532
  rw [ProductNode2531Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 364824592 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 364824593 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2532Value
def ProductNode2533 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode2532
theorem ProductNode2533Value : ProductNode2533 = (word 1929817604 975042621 383692733 1379832778 0 0 0 0) := by
  unfold ProductNode2533
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode2532Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 364824592 0 0 0 0 0 0 0 1929817604 975042621 383692733 1379832778 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2533Value
def ProductNode2534 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2533
theorem ProductNode2534Value : ProductNode2534 = (word 1929817605 975042621 383692733 1379832778 0 0 0 0) := by
  unfold ProductNode2534
  rw [ProductNode2533Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1929817604 975042621 383692733 1379832778 0 0 0 0 1929817605 975042621 383692733 1379832778 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2534Value
def ProductNode2535 : WideExact := ProductNode2531 ^ 0
theorem ProductNode2535Value : ProductNode2535 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2535
  rw [ProductNode2531Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2535Value
def ProductNode2536 : WideExact := ProductNode2531 ^ 1
theorem ProductNode2536Value : ProductNode2536 = (word 364824593 0 0 0 0 0 0 0) := by
  unfold ProductNode2536
  have hp := ProductNode2535Value
  change (ProductNode2531) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2531Value] at hp
  rw [ProductNode2531Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 364824593 0 0 0 0 0 0 0 364824593 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2536Value
def ProductNode2537 : WideExact := ProductNode2531 ^ 2
theorem ProductNode2537Value : ProductNode2537 = (word 1665681185 0 0 0 0 0 0 0) := by
  unfold ProductNode2537
  have hp := ProductNode2536Value
  change (ProductNode2531) ^ 1 = (word 364824593 0 0 0 0 0 0 0) at hp
  rw [ProductNode2531Value] at hp
  rw [ProductNode2531Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 364824593 0 0 0 0 0 0 0 364824593 0 0 0 0 0 0 0 1665681185 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2537Value
def ProductNode2538 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2537
theorem ProductNode2538Value : ProductNode2538 = (word 1183878723 0 0 0 0 0 0 0) := by
  unfold ProductNode2538
  rw [ProductNode2537Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1665681185 0 0 0 0 0 0 0 1183878723 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2538Value
def ProductNode2539 : WideExact := ProductNode2538 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2539Value : ProductNode2539 = (word 1183878722 0 0 0 0 0 0 0) := by
  unfold ProductNode2539
  rw [ProductNode2538Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1183878722 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1183878723 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2539Value
def ProductNode2540 : WideExact := ProductNode2539 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2540Value : ProductNode2540 = (word 1183878721 0 0 0 0 0 0 0) := by
  unfold ProductNode2540
  rw [ProductNode2539Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1183878721 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1183878722 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2540Value
def ProductNode2541 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode2540
theorem ProductNode2541Value : ProductNode2541 = (word 2052283324 1361563381 2002820042 1141536484 0 0 0 0) := by
  unfold ProductNode2541
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode2540Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 1183878721 0 0 0 0 0 0 0 2052283324 1361563381 2002820042 1141536484 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2541Value
def ProductNode2542 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2541
theorem ProductNode2542Value : ProductNode2542 = (word 2052283325 1361563381 2002820042 1141536484 0 0 0 0) := by
  unfold ProductNode2542
  rw [ProductNode2541Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2052283324 1361563381 2002820042 1141536484 0 0 0 0 2052283325 1361563381 2002820042 1141536484 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2542Value
def ProductNode2543 : WideExact := ProductNode2539 ^ 0
theorem ProductNode2543Value : ProductNode2543 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2543
  rw [ProductNode2539Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2543Value
def ProductNode2544 : WideExact := ProductNode2539 ^ 1
theorem ProductNode2544Value : ProductNode2544 = (word 1183878722 0 0 0 0 0 0 0) := by
  unfold ProductNode2544
  have hp := ProductNode2543Value
  change (ProductNode2539) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2539Value] at hp
  rw [ProductNode2539Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1183878722 0 0 0 0 0 0 0 1183878722 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2544Value
def ProductNode2545 : WideExact := ProductNode2539 ^ 2
theorem ProductNode2545Value : ProductNode2545 = (word 406063069 0 0 0 0 0 0 0) := by
  unfold ProductNode2545
  have hp := ProductNode2544Value
  change (ProductNode2539) ^ 1 = (word 1183878722 0 0 0 0 0 0 0) at hp
  rw [ProductNode2539Value] at hp
  rw [ProductNode2539Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1183878722 0 0 0 0 0 0 0 1183878722 0 0 0 0 0 0 0 406063069 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2545Value
def ProductNode2546 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2545
theorem ProductNode2546Value : ProductNode2546 = (word 812126138 0 0 0 0 0 0 0) := by
  unfold ProductNode2546
  rw [ProductNode2545Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 406063069 0 0 0 0 0 0 0 812126138 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2546Value
def ProductNode2547 : WideExact := ProductNode2546 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2547Value : ProductNode2547 = (word 812126137 0 0 0 0 0 0 0) := by
  unfold ProductNode2547
  rw [ProductNode2546Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 812126137 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 812126138 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2547Value
def ProductNode2548 : WideExact := ProductNode2547 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2548Value : ProductNode2548 = (word 812126136 0 0 0 0 0 0 0) := by
  unfold ProductNode2548
  rw [ProductNode2547Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 812126136 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 812126137 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2548Value
def ProductNode2549 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode2548
theorem ProductNode2549Value : ProductNode2549 = (word 324631223 1562440252 627379340 1173094102 0 0 0 0) := by
  unfold ProductNode2549
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode2548Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 812126136 0 0 0 0 0 0 0 324631223 1562440252 627379340 1173094102 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2549Value
end AspisRefine.PinnedArithmetic
