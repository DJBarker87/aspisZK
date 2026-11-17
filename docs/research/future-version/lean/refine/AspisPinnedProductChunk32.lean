import AspisPinnedProductChunk31
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1
def ProductNode2400 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2399
theorem ProductNode2400Value : ProductNode2400 = (word 925115822 0 0 0 0 0 0 0) := by
  unfold ProductNode2400
  rw [ProductNode2399Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 462557911 0 0 0 0 0 0 0 925115822 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2400Value
def ProductNode2401 : WideExact := ProductNode2400 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2401Value : ProductNode2401 = (word 925115821 0 0 0 0 0 0 0) := by
  unfold ProductNode2401
  rw [ProductNode2400Value]
  exact product_sub (word 925115822 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 925115821 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 925115821 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 925115822 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2401Value
def ProductNode2402 : WideExact := ProductNode2401 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2402Value : ProductNode2402 = (word 925115820 0 0 0 0 0 0 0) := by
  unfold ProductNode2402
  rw [ProductNode2401Value]
  exact product_sub (word 925115821 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 925115820 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 925115820 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 925115821 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2402Value
def ProductNode2403 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode2402
theorem ProductNode2403Value : ProductNode2403 = (word 979638991 1695298807 1399294150 236116247 0 0 0 0) := by
  unfold ProductNode2403
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode2402Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 925115820 0 0 0 0 0 0 0 979638991 1695298807 1399294150 236116247 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2403Value
def ProductNode2404 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2403
theorem ProductNode2404Value : ProductNode2404 = (word 979638992 1695298807 1399294150 236116247 0 0 0 0) := by
  unfold ProductNode2404
  rw [ProductNode2403Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 979638991 1695298807 1399294150 236116247 0 0 0 0 979638992 1695298807 1399294150 236116247 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2404Value
def ProductNode2405 : WideExact := ProductNode2401 ^ 0
theorem ProductNode2405Value : ProductNode2405 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2405
  rw [ProductNode2401Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2405Value
def ProductNode2406 : WideExact := ProductNode2401 ^ 1
theorem ProductNode2406Value : ProductNode2406 = (word 925115821 0 0 0 0 0 0 0) := by
  unfold ProductNode2406
  have hp := ProductNode2405Value
  change (ProductNode2401) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2401Value] at hp
  rw [ProductNode2401Value]
  exact product_power (word 925115821 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 925115821 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 925115821 0 0 0 0 0 0 0 925115821 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2406Value
def ProductNode2407 : WideExact := ProductNode2401 ^ 2
theorem ProductNode2407Value : ProductNode2407 = (word 200577407 0 0 0 0 0 0 0) := by
  unfold ProductNode2407
  have hp := ProductNode2406Value
  change (ProductNode2401) ^ 1 = (word 925115821 0 0 0 0 0 0 0) at hp
  rw [ProductNode2401Value] at hp
  rw [ProductNode2401Value]
  exact product_power (word 925115821 0 0 0 0 0 0 0) (word 925115821 0 0 0 0 0 0 0) (word 200577407 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 925115821 0 0 0 0 0 0 0 925115821 0 0 0 0 0 0 0 200577407 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2407Value
def ProductNode2408 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2407
theorem ProductNode2408Value : ProductNode2408 = (word 401154814 0 0 0 0 0 0 0) := by
  unfold ProductNode2408
  rw [ProductNode2407Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 200577407 0 0 0 0 0 0 0 401154814 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2408Value
def ProductNode2409 : WideExact := ProductNode2408 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2409Value : ProductNode2409 = (word 401154813 0 0 0 0 0 0 0) := by
  unfold ProductNode2409
  rw [ProductNode2408Value]
  exact product_sub (word 401154814 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 401154813 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 401154813 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 401154814 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2409Value
def ProductNode2410 : WideExact := ProductNode2409 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2410Value : ProductNode2410 = (word 401154812 0 0 0 0 0 0 0) := by
  unfold ProductNode2410
  rw [ProductNode2409Value]
  exact product_sub (word 401154813 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 401154812 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 401154812 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 401154813 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2410Value
def ProductNode2411 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode2410
theorem ProductNode2411Value : ProductNode2411 = (word 282628321 1538373556 1845554047 1902903897 0 0 0 0) := by
  unfold ProductNode2411
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode2410Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 401154812 0 0 0 0 0 0 0 282628321 1538373556 1845554047 1902903897 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2411Value
def ProductNode2412 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2411
theorem ProductNode2412Value : ProductNode2412 = (word 282628322 1538373556 1845554047 1902903897 0 0 0 0) := by
  unfold ProductNode2412
  rw [ProductNode2411Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 282628321 1538373556 1845554047 1902903897 0 0 0 0 282628322 1538373556 1845554047 1902903897 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2412Value
def ProductNode2413 : WideExact := ProductNode2409 ^ 0
theorem ProductNode2413Value : ProductNode2413 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2413
  rw [ProductNode2409Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2413Value
def ProductNode2414 : WideExact := ProductNode2409 ^ 1
theorem ProductNode2414Value : ProductNode2414 = (word 401154813 0 0 0 0 0 0 0) := by
  unfold ProductNode2414
  have hp := ProductNode2413Value
  change (ProductNode2409) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2409Value] at hp
  rw [ProductNode2409Value]
  exact product_power (word 401154813 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 401154813 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 401154813 0 0 0 0 0 0 0 401154813 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2414Value
def ProductNode2415 : WideExact := ProductNode2409 ^ 2
theorem ProductNode2415Value : ProductNode2415 = (word 801742653 0 0 0 0 0 0 0) := by
  unfold ProductNode2415
  have hp := ProductNode2414Value
  change (ProductNode2409) ^ 1 = (word 401154813 0 0 0 0 0 0 0) at hp
  rw [ProductNode2409Value] at hp
  rw [ProductNode2409Value]
  exact product_power (word 401154813 0 0 0 0 0 0 0) (word 401154813 0 0 0 0 0 0 0) (word 801742653 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 401154813 0 0 0 0 0 0 0 401154813 0 0 0 0 0 0 0 801742653 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2415Value
def ProductNode2416 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2415
theorem ProductNode2416Value : ProductNode2416 = (word 1603485306 0 0 0 0 0 0 0) := by
  unfold ProductNode2416
  rw [ProductNode2415Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 801742653 0 0 0 0 0 0 0 1603485306 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2416Value
def ProductNode2417 : WideExact := ProductNode2416 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2417Value : ProductNode2417 = (word 1603485305 0 0 0 0 0 0 0) := by
  unfold ProductNode2417
  rw [ProductNode2416Value]
  exact product_sub (word 1603485306 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1603485305 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1603485305 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1603485306 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2417Value
def ProductNode2418 : WideExact := ProductNode2417 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2418Value : ProductNode2418 = (word 1603485304 0 0 0 0 0 0 0) := by
  unfold ProductNode2418
  rw [ProductNode2417Value]
  exact product_sub (word 1603485305 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1603485304 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1603485304 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1603485305 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2418Value
def ProductNode2419 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode2418
theorem ProductNode2419Value : ProductNode2419 = (word 1757633747 2067950379 484889948 1115215746 0 0 0 0) := by
  unfold ProductNode2419
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode2418Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 1603485304 0 0 0 0 0 0 0 1757633747 2067950379 484889948 1115215746 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2419Value
def ProductNode2420 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2419
theorem ProductNode2420Value : ProductNode2420 = (word 1757633748 2067950379 484889948 1115215746 0 0 0 0) := by
  unfold ProductNode2420
  rw [ProductNode2419Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1757633747 2067950379 484889948 1115215746 0 0 0 0 1757633748 2067950379 484889948 1115215746 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2420Value
def ProductNode2421 : WideExact := ProductNode2417 ^ 0
theorem ProductNode2421Value : ProductNode2421 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2421
  rw [ProductNode2417Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2421Value
def ProductNode2422 : WideExact := ProductNode2417 ^ 1
theorem ProductNode2422Value : ProductNode2422 = (word 1603485305 0 0 0 0 0 0 0) := by
  unfold ProductNode2422
  have hp := ProductNode2421Value
  change (ProductNode2417) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2417Value] at hp
  rw [ProductNode2417Value]
  exact product_power (word 1603485305 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1603485305 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1603485305 0 0 0 0 0 0 0 1603485305 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2422Value
def ProductNode2423 : WideExact := ProductNode2417 ^ 2
theorem ProductNode2423Value : ProductNode2423 = (word 1670516558 0 0 0 0 0 0 0) := by
  unfold ProductNode2423
  have hp := ProductNode2422Value
  change (ProductNode2417) ^ 1 = (word 1603485305 0 0 0 0 0 0 0) at hp
  rw [ProductNode2417Value] at hp
  rw [ProductNode2417Value]
  exact product_power (word 1603485305 0 0 0 0 0 0 0) (word 1603485305 0 0 0 0 0 0 0) (word 1670516558 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1603485305 0 0 0 0 0 0 0 1603485305 0 0 0 0 0 0 0 1670516558 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2423Value
def ProductNode2424 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2423
theorem ProductNode2424Value : ProductNode2424 = (word 1193549469 0 0 0 0 0 0 0) := by
  unfold ProductNode2424
  rw [ProductNode2423Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1670516558 0 0 0 0 0 0 0 1193549469 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2424Value
def ProductNode2425 : WideExact := ProductNode2424 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2425Value : ProductNode2425 = (word 1193549468 0 0 0 0 0 0 0) := by
  unfold ProductNode2425
  rw [ProductNode2424Value]
  exact product_sub (word 1193549469 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1193549468 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1193549468 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1193549469 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2425Value
def ProductNode2426 : WideExact := ProductNode2425 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2426Value : ProductNode2426 = (word 1193549467 0 0 0 0 0 0 0) := by
  unfold ProductNode2426
  rw [ProductNode2425Value]
  exact product_sub (word 1193549468 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1193549467 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1193549467 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1193549468 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2426Value
def ProductNode2427 : WideExact := (LiteralOpeningView.eK Final05Point) * ProductNode2426
theorem ProductNode2427Value : ProductNode2427 = (word 1799634339 1990137900 1621233851 1290278922 0 0 0 0) := by
  unfold ProductNode2427
  rw [show (LiteralOpeningView.eK Final05Point) = (word 639854340 1505613629 721457992 715650501 0 0 0 0) from rfl]
  rw [ProductNode2426Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 1193549467 0 0 0 0 0 0 0 1799634339 1990137900 1621233851 1290278922 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2427Value
def ProductNode2428 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2427
theorem ProductNode2428Value : ProductNode2428 = (word 1799634340 1990137900 1621233851 1290278922 0 0 0 0) := by
  unfold ProductNode2428
  rw [ProductNode2427Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1799634339 1990137900 1621233851 1290278922 0 0 0 0 1799634340 1990137900 1621233851 1290278922 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2428Value
def ProductNode2429 : WideExact := ProductNode2425 ^ 0
theorem ProductNode2429Value : ProductNode2429 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2429
  rw [ProductNode2425Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2429Value
def ProductNode2430 : WideExact := ProductNode2425 ^ 1
theorem ProductNode2430Value : ProductNode2430 = (word 1193549468 0 0 0 0 0 0 0) := by
  unfold ProductNode2430
  have hp := ProductNode2429Value
  change (ProductNode2425) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2425Value] at hp
  rw [ProductNode2425Value]
  exact product_power (word 1193549468 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1193549468 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1193549468 0 0 0 0 0 0 0 1193549468 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2430Value
def ProductNode2431 : WideExact := ProductNode2425 ^ 2
theorem ProductNode2431Value : ProductNode2431 = (word 1326648118 0 0 0 0 0 0 0) := by
  unfold ProductNode2431
  have hp := ProductNode2430Value
  change (ProductNode2425) ^ 1 = (word 1193549468 0 0 0 0 0 0 0) at hp
  rw [ProductNode2425Value] at hp
  rw [ProductNode2425Value]
  exact product_power (word 1193549468 0 0 0 0 0 0 0) (word 1193549468 0 0 0 0 0 0 0) (word 1326648118 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1193549468 0 0 0 0 0 0 0 1193549468 0 0 0 0 0 0 0 1326648118 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2431Value
def ProductNode2432 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2431
theorem ProductNode2432Value : ProductNode2432 = (word 505812589 0 0 0 0 0 0 0) := by
  unfold ProductNode2432
  rw [ProductNode2431Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1326648118 0 0 0 0 0 0 0 505812589 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2432Value
def ProductNode2433 : WideExact := ProductNode2432 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2433Value : ProductNode2433 = (word 505812588 0 0 0 0 0 0 0) := by
  unfold ProductNode2433
  rw [ProductNode2432Value]
  exact product_sub (word 505812589 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 505812588 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 505812588 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 505812589 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2433Value
def ProductNode2434 : WideExact := ProductNode2428 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode2434Value : ProductNode2434 = (word 1799634340 1990137900 1621233851 1290278922 0 0 0 0) := by
  unfold ProductNode2434
  rw [ProductNode2428Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode2434Value
def ProductNode2435 : WideExact := ProductNode2420 * ProductNode2434
theorem ProductNode2435Value : ProductNode2435 = (word 1806262162 1041055099 186961088 92065913 0 0 0 0) := by
  unfold ProductNode2435
  rw [ProductNode2420Value,ProductNode2434Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1757633748 2067950379 484889948 1115215746 0 0 0 0 1799634340 1990137900 1621233851 1290278922 0 0 0 0 1806262162 1041055099 186961088 92065913 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2435Value
def ProductNode2436 : WideExact := ProductNode2412 * ProductNode2435
theorem ProductNode2436Value : ProductNode2436 = (word 726880075 1008375922 1796352086 1681051697 0 0 0 0) := by
  unfold ProductNode2436
  rw [ProductNode2412Value,ProductNode2435Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 282628322 1538373556 1845554047 1902903897 0 0 0 0 1806262162 1041055099 186961088 92065913 0 0 0 0 726880075 1008375922 1796352086 1681051697 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2436Value
def ProductNode2437 : WideExact := ProductNode2404 * ProductNode2436
theorem ProductNode2437Value : ProductNode2437 = (word 1401147677 346978165 206447911 400488168 0 0 0 0) := by
  unfold ProductNode2437
  rw [ProductNode2404Value,ProductNode2436Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 979638992 1695298807 1399294150 236116247 0 0 0 0 726880075 1008375922 1796352086 1681051697 0 0 0 0 1401147677 346978165 206447911 400488168 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2437Value
def ProductNode2438 : WideExact := ProductNode2396 * ProductNode2437
theorem ProductNode2438Value : ProductNode2438 = (word 408266901 723624404 164371740 2058317489 0 0 0 0) := by
  unfold ProductNode2438
  rw [ProductNode2396Value,ProductNode2437Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 465672269 1903226685 1139520818 1485673647 0 0 0 0 1401147677 346978165 206447911 400488168 0 0 0 0 408266901 723624404 164371740 2058317489 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2438Value
def ProductNode2439 : WideExact := ProductNode2388 * ProductNode2438
theorem ProductNode2439Value : ProductNode2439 = (word 1434896070 1344140780 617672815 1860362901 0 0 0 0) := by
  unfold ProductNode2439
  rw [ProductNode2388Value,ProductNode2438Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1434312753 810348567 701350846 1711598249 0 0 0 0 408266901 723624404 164371740 2058317489 0 0 0 0 1434896070 1344140780 617672815 1860362901 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2439Value
def ProductNode2440 : WideExact := (word 408230653 0 0 0 0 0 0 0) ^ 0
theorem ProductNode2440Value : ProductNode2440 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2440
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2440Value
def ProductNode2441 : WideExact := (word 408230653 0 0 0 0 0 0 0) ^ 1
theorem ProductNode2441Value : ProductNode2441 = (word 408230653 0 0 0 0 0 0 0) := by
  unfold ProductNode2441
  have hp := ProductNode2440Value
  change ((word 408230653 0 0 0 0 0 0 0)) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 408230653 0 0 0 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  exact product_power (word 408230653 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 408230653 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 408230653 0 0 0 0 0 0 0 408230653 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2441Value
def ProductNode2442 : WideExact := (word 408230653 0 0 0 0 0 0 0) ^ 2
theorem ProductNode2442Value : ProductNode2442 = (word 1668972733 0 0 0 0 0 0 0) := by
  unfold ProductNode2442
  have hp := ProductNode2441Value
  change ((word 408230653 0 0 0 0 0 0 0)) ^ 1 = (word 408230653 0 0 0 0 0 0 0) at hp
  change (word 408230653 0 0 0 0 0 0 0) ^ 1 = (word 408230653 0 0 0 0 0 0 0) at hp
  exact product_power (word 408230653 0 0 0 0 0 0 0) (word 408230653 0 0 0 0 0 0 0) (word 1668972733 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 408230653 0 0 0 0 0 0 0 408230653 0 0 0 0 0 0 0 1668972733 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2442Value
def ProductNode2443 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2442
theorem ProductNode2443Value : ProductNode2443 = (word 1190461819 0 0 0 0 0 0 0) := by
  unfold ProductNode2443
  rw [ProductNode2442Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1668972733 0 0 0 0 0 0 0 1190461819 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2443Value
def ProductNode2444 : WideExact := ProductNode2443 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2444Value : ProductNode2444 = (word 1190461818 0 0 0 0 0 0 0) := by
  unfold ProductNode2444
  rw [ProductNode2443Value]
  exact product_sub (word 1190461819 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1190461818 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1190461818 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1190461819 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2444Value
def ProductNode2445 : WideExact := ProductNode2444 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2445Value : ProductNode2445 = (word 1190461817 0 0 0 0 0 0 0) := by
  unfold ProductNode2445
  rw [ProductNode2444Value]
  exact product_sub (word 1190461818 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1190461817 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1190461817 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1190461818 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2445Value
def ProductNode2446 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode2445
theorem ProductNode2446Value : ProductNode2446 = (word 1835006304 339246913 1385754270 1481562930 0 0 0 0) := by
  unfold ProductNode2446
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode2445Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 1190461817 0 0 0 0 0 0 0 1835006304 339246913 1385754270 1481562930 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2446Value
def ProductNode2447 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2446
theorem ProductNode2447Value : ProductNode2447 = (word 1835006305 339246913 1385754270 1481562930 0 0 0 0) := by
  unfold ProductNode2447
  rw [ProductNode2446Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1835006304 339246913 1385754270 1481562930 0 0 0 0 1835006305 339246913 1385754270 1481562930 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2447Value
def ProductNode2448 : WideExact := ProductNode2444 ^ 0
theorem ProductNode2448Value : ProductNode2448 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2448
  rw [ProductNode2444Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2448Value
def ProductNode2449 : WideExact := ProductNode2444 ^ 1
theorem ProductNode2449Value : ProductNode2449 = (word 1190461818 0 0 0 0 0 0 0) := by
  unfold ProductNode2449
  have hp := ProductNode2448Value
  change (ProductNode2444) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2444Value] at hp
  rw [ProductNode2444Value]
  exact product_power (word 1190461818 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1190461818 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1190461818 0 0 0 0 0 0 0 1190461818 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2449Value
def ProductNode2450 : WideExact := ProductNode2444 ^ 2
theorem ProductNode2450Value : ProductNode2450 = (word 853277881 0 0 0 0 0 0 0) := by
  unfold ProductNode2450
  have hp := ProductNode2449Value
  change (ProductNode2444) ^ 1 = (word 1190461818 0 0 0 0 0 0 0) at hp
  rw [ProductNode2444Value] at hp
  rw [ProductNode2444Value]
  exact product_power (word 1190461818 0 0 0 0 0 0 0) (word 1190461818 0 0 0 0 0 0 0) (word 853277881 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1190461818 0 0 0 0 0 0 0 1190461818 0 0 0 0 0 0 0 853277881 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2450Value
def ProductNode2451 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2450
theorem ProductNode2451Value : ProductNode2451 = (word 1706555762 0 0 0 0 0 0 0) := by
  unfold ProductNode2451
  rw [ProductNode2450Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 853277881 0 0 0 0 0 0 0 1706555762 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2451Value
def ProductNode2452 : WideExact := ProductNode2451 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2452Value : ProductNode2452 = (word 1706555761 0 0 0 0 0 0 0) := by
  unfold ProductNode2452
  rw [ProductNode2451Value]
  exact product_sub (word 1706555762 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1706555761 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1706555761 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1706555762 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2452Value
def ProductNode2453 : WideExact := ProductNode2452 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2453Value : ProductNode2453 = (word 1706555760 0 0 0 0 0 0 0) := by
  unfold ProductNode2453
  rw [ProductNode2452Value]
  exact product_sub (word 1706555761 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1706555760 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1706555760 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1706555761 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2453Value
def ProductNode2454 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode2453
theorem ProductNode2454Value : ProductNode2454 = (word 1659160714 963101195 1522176693 1973199571 0 0 0 0) := by
  unfold ProductNode2454
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode2453Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 1706555760 0 0 0 0 0 0 0 1659160714 963101195 1522176693 1973199571 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2454Value
def ProductNode2455 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2454
theorem ProductNode2455Value : ProductNode2455 = (word 1659160715 963101195 1522176693 1973199571 0 0 0 0) := by
  unfold ProductNode2455
  rw [ProductNode2454Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1659160714 963101195 1522176693 1973199571 0 0 0 0 1659160715 963101195 1522176693 1973199571 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2455Value
def ProductNode2456 : WideExact := ProductNode2452 ^ 0
theorem ProductNode2456Value : ProductNode2456 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2456
  rw [ProductNode2452Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2456Value
def ProductNode2457 : WideExact := ProductNode2452 ^ 1
theorem ProductNode2457Value : ProductNode2457 = (word 1706555761 0 0 0 0 0 0 0) := by
  unfold ProductNode2457
  have hp := ProductNode2456Value
  change (ProductNode2452) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2452Value] at hp
  rw [ProductNode2452Value]
  exact product_power (word 1706555761 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1706555761 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1706555761 0 0 0 0 0 0 0 1706555761 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2457Value
def ProductNode2458 : WideExact := ProductNode2452 ^ 2
theorem ProductNode2458Value : ProductNode2458 = (word 225468917 0 0 0 0 0 0 0) := by
  unfold ProductNode2458
  have hp := ProductNode2457Value
  change (ProductNode2452) ^ 1 = (word 1706555761 0 0 0 0 0 0 0) at hp
  rw [ProductNode2452Value] at hp
  rw [ProductNode2452Value]
  exact product_power (word 1706555761 0 0 0 0 0 0 0) (word 1706555761 0 0 0 0 0 0 0) (word 225468917 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1706555761 0 0 0 0 0 0 0 1706555761 0 0 0 0 0 0 0 225468917 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2458Value
def ProductNode2459 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2458
theorem ProductNode2459Value : ProductNode2459 = (word 450937834 0 0 0 0 0 0 0) := by
  unfold ProductNode2459
  rw [ProductNode2458Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 225468917 0 0 0 0 0 0 0 450937834 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2459Value
def ProductNode2460 : WideExact := ProductNode2459 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2460Value : ProductNode2460 = (word 450937833 0 0 0 0 0 0 0) := by
  unfold ProductNode2460
  rw [ProductNode2459Value]
  exact product_sub (word 450937834 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 450937833 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 450937833 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 450937834 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2460Value
def ProductNode2461 : WideExact := ProductNode2460 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2461Value : ProductNode2461 = (word 450937832 0 0 0 0 0 0 0) := by
  unfold ProductNode2461
  rw [ProductNode2460Value]
  exact product_sub (word 450937833 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 450937832 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 450937832 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 450937833 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2461Value
def ProductNode2462 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode2461
theorem ProductNode2462Value : ProductNode2462 = (word 992269515 2022106050 826220746 1180507891 0 0 0 0) := by
  unfold ProductNode2462
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode2461Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 450937832 0 0 0 0 0 0 0 992269515 2022106050 826220746 1180507891 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2462Value
def ProductNode2463 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2462
theorem ProductNode2463Value : ProductNode2463 = (word 992269516 2022106050 826220746 1180507891 0 0 0 0) := by
  unfold ProductNode2463
  rw [ProductNode2462Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 992269515 2022106050 826220746 1180507891 0 0 0 0 992269516 2022106050 826220746 1180507891 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2463Value
def ProductNode2464 : WideExact := ProductNode2460 ^ 0
theorem ProductNode2464Value : ProductNode2464 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2464
  rw [ProductNode2460Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2464Value
def ProductNode2465 : WideExact := ProductNode2460 ^ 1
theorem ProductNode2465Value : ProductNode2465 = (word 450937833 0 0 0 0 0 0 0) := by
  unfold ProductNode2465
  have hp := ProductNode2464Value
  change (ProductNode2460) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2460Value] at hp
  rw [ProductNode2460Value]
  exact product_power (word 450937833 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 450937833 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 450937833 0 0 0 0 0 0 0 450937833 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2465Value
def ProductNode2466 : WideExact := ProductNode2460 ^ 2
theorem ProductNode2466Value : ProductNode2466 = (word 1196532822 0 0 0 0 0 0 0) := by
  unfold ProductNode2466
  have hp := ProductNode2465Value
  change (ProductNode2460) ^ 1 = (word 450937833 0 0 0 0 0 0 0) at hp
  rw [ProductNode2460Value] at hp
  rw [ProductNode2460Value]
  exact product_power (word 450937833 0 0 0 0 0 0 0) (word 450937833 0 0 0 0 0 0 0) (word 1196532822 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 450937833 0 0 0 0 0 0 0 450937833 0 0 0 0 0 0 0 1196532822 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2466Value
def ProductNode2467 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2466
theorem ProductNode2467Value : ProductNode2467 = (word 245581997 0 0 0 0 0 0 0) := by
  unfold ProductNode2467
  rw [ProductNode2466Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1196532822 0 0 0 0 0 0 0 245581997 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2467Value
def ProductNode2468 : WideExact := ProductNode2467 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2468Value : ProductNode2468 = (word 245581996 0 0 0 0 0 0 0) := by
  unfold ProductNode2468
  rw [ProductNode2467Value]
  exact product_sub (word 245581997 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 245581996 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 245581996 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 245581997 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2468Value
def ProductNode2469 : WideExact := ProductNode2468 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2469Value : ProductNode2469 = (word 245581995 0 0 0 0 0 0 0) := by
  unfold ProductNode2469
  rw [ProductNode2468Value]
  exact product_sub (word 245581996 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 245581995 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 245581995 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 245581996 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2469Value
def ProductNode2470 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode2469
theorem ProductNode2470Value : ProductNode2470 = (word 663137439 596606992 226809595 517713270 0 0 0 0) := by
  unfold ProductNode2470
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode2469Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 245581995 0 0 0 0 0 0 0 663137439 596606992 226809595 517713270 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2470Value
def ProductNode2471 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2470
theorem ProductNode2471Value : ProductNode2471 = (word 663137440 596606992 226809595 517713270 0 0 0 0) := by
  unfold ProductNode2471
  rw [ProductNode2470Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 663137439 596606992 226809595 517713270 0 0 0 0 663137440 596606992 226809595 517713270 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2471Value
def ProductNode2472 : WideExact := ProductNode2468 ^ 0
theorem ProductNode2472Value : ProductNode2472 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2472
  rw [ProductNode2468Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2472Value
def ProductNode2473 : WideExact := ProductNode2468 ^ 1
theorem ProductNode2473Value : ProductNode2473 = (word 245581996 0 0 0 0 0 0 0) := by
  unfold ProductNode2473
  have hp := ProductNode2472Value
  change (ProductNode2468) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2468Value] at hp
  rw [ProductNode2468Value]
  exact product_power (word 245581996 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 245581996 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 245581996 0 0 0 0 0 0 0 245581996 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2473Value
def ProductNode2474 : WideExact := ProductNode2468 ^ 2
theorem ProductNode2474Value : ProductNode2474 = (word 1901444032 0 0 0 0 0 0 0) := by
  unfold ProductNode2474
  have hp := ProductNode2473Value
  change (ProductNode2468) ^ 1 = (word 245581996 0 0 0 0 0 0 0) at hp
  rw [ProductNode2468Value] at hp
  rw [ProductNode2468Value]
  exact product_power (word 245581996 0 0 0 0 0 0 0) (word 245581996 0 0 0 0 0 0 0) (word 1901444032 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 245581996 0 0 0 0 0 0 0 245581996 0 0 0 0 0 0 0 1901444032 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2474Value
end AspisRefine.PinnedArithmetic
