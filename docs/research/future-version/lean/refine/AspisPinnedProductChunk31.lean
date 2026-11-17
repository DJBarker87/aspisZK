import AspisPinnedProductChunk30
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1
attribute [local irreducible] word
def ProductNode2325 : WideExact := ProductNode2319 ^ 2
theorem ProductNode2325Value : ProductNode2325 = (word 522181598 0 0 0 0 0 0 0) := by
  unfold ProductNode2325
  have hp := ProductNode2324Value
  change (ProductNode2319) ^ 1 = (word 583854332 0 0 0 0 0 0 0) at hp
  rw [ProductNode2319Value] at hp
  rw [ProductNode2319Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 583854332 0 0 0 0 0 0 0 583854332 0 0 0 0 0 0 0 522181598 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2325Value
def ProductNode2326 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2325
theorem ProductNode2326Value : ProductNode2326 = (word 1044363196 0 0 0 0 0 0 0) := by
  unfold ProductNode2326
  rw [ProductNode2325Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 522181598 0 0 0 0 0 0 0 1044363196 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2326Value
def ProductNode2327 : WideExact := ProductNode2326 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2327Value : ProductNode2327 = (word 1044363195 0 0 0 0 0 0 0) := by
  unfold ProductNode2327
  rw [ProductNode2326Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1044363195 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1044363196 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2327Value
def ProductNode2328 : WideExact := ProductNode2322 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode2328Value : ProductNode2328 = (word 597693985 1060333538 672835047 402482883 0 0 0 0) := by
  unfold ProductNode2328
  rw [ProductNode2322Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode2328Value
def ProductNode2329 : WideExact := ProductNode2314 * ProductNode2328
theorem ProductNode2329Value : ProductNode2329 = (word 404123012 487645927 1154263496 1946447998 0 0 0 0) := by
  unfold ProductNode2329
  rw [ProductNode2314Value,ProductNode2328Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 20911773 959732426 1316481271 818065859 0 0 0 0 597693985 1060333538 672835047 402482883 0 0 0 0 404123012 487645927 1154263496 1946447998 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2329Value
def ProductNode2330 : WideExact := ProductNode2306 * ProductNode2329
theorem ProductNode2330Value : ProductNode2330 = (word 398232537 476357590 369913789 1930847964 0 0 0 0) := by
  unfold ProductNode2330
  rw [ProductNode2306Value,ProductNode2329Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 659781057 311662812 1044797435 1992477487 0 0 0 0 404123012 487645927 1154263496 1946447998 0 0 0 0 398232537 476357590 369913789 1930847964 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2330Value
def ProductNode2331 : WideExact := ProductNode2298 * ProductNode2330
theorem ProductNode2331Value : ProductNode2331 = (word 54551508 157340349 1679295218 199276606 0 0 0 0) := by
  unfold ProductNode2331
  rw [ProductNode2298Value,ProductNode2330Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2002713175 1458142440 217961948 1036186924 0 0 0 0 398232537 476357590 369913789 1930847964 0 0 0 0 54551508 157340349 1679295218 199276606 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2331Value
def ProductNode2332 : WideExact := ProductNode2290 * ProductNode2331
theorem ProductNode2332Value : ProductNode2332 = (word 312526332 2129976901 1766583150 428533885 0 0 0 0) := by
  unfold ProductNode2332
  rw [ProductNode2290Value,ProductNode2331Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1990854806 299165224 1850278961 1780223842 0 0 0 0 54551508 157340349 1679295218 199276606 0 0 0 0 312526332 2129976901 1766583150 428533885 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2332Value
def ProductNode2333 : WideExact := ProductNode2282 * ProductNode2332
theorem ProductNode2333Value : ProductNode2333 = (word 1783482475 1909454126 1130455881 491201313 0 0 0 0) := by
  unfold ProductNode2333
  rw [ProductNode2282Value,ProductNode2332Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1994452474 1089184160 1044217877 852597711 0 0 0 0 312526332 2129976901 1766583150 428533885 0 0 0 0 1783482475 1909454126 1130455881 491201313 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2333Value
def ProductNode2334 : WideExact := (word 234342612 0 0 0 0 0 0 0) ^ 0
theorem ProductNode2334Value : ProductNode2334 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2334
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2334Value
def ProductNode2335 : WideExact := (word 234342612 0 0 0 0 0 0 0) ^ 1
theorem ProductNode2335Value : ProductNode2335 = (word 234342612 0 0 0 0 0 0 0) := by
  unfold ProductNode2335
  have hp := ProductNode2334Value
  change ((word 234342612 0 0 0 0 0 0 0)) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 234342612 0 0 0 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 234342612 0 0 0 0 0 0 0 234342612 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2335Value
def ProductNode2336 : WideExact := (word 234342612 0 0 0 0 0 0 0) ^ 2
theorem ProductNode2336Value : ProductNode2336 = (word 808068101 0 0 0 0 0 0 0) := by
  unfold ProductNode2336
  have hp := ProductNode2335Value
  change ((word 234342612 0 0 0 0 0 0 0)) ^ 1 = (word 234342612 0 0 0 0 0 0 0) at hp
  change (word 234342612 0 0 0 0 0 0 0) ^ 1 = (word 234342612 0 0 0 0 0 0 0) at hp
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 234342612 0 0 0 0 0 0 0 234342612 0 0 0 0 0 0 0 808068101 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2336Value
def ProductNode2337 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2336
theorem ProductNode2337Value : ProductNode2337 = (word 1616136202 0 0 0 0 0 0 0) := by
  unfold ProductNode2337
  rw [ProductNode2336Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 808068101 0 0 0 0 0 0 0 1616136202 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2337Value
def ProductNode2338 : WideExact := ProductNode2337 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2338Value : ProductNode2338 = (word 1616136201 0 0 0 0 0 0 0) := by
  unfold ProductNode2338
  rw [ProductNode2337Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1616136201 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1616136202 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2338Value
def ProductNode2339 : WideExact := ProductNode2338 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2339Value : ProductNode2339 = (word 1616136200 0 0 0 0 0 0 0) := by
  unfold ProductNode2339
  rw [ProductNode2338Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1616136200 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1616136201 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2339Value
def ProductNode2340 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode2339
theorem ProductNode2340Value : ProductNode2340 = (word 76301874 860588930 1535903117 1019544619 0 0 0 0) := by
  unfold ProductNode2340
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode2339Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 1616136200 0 0 0 0 0 0 0 76301874 860588930 1535903117 1019544619 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2340Value
def ProductNode2341 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2340
theorem ProductNode2341Value : ProductNode2341 = (word 76301875 860588930 1535903117 1019544619 0 0 0 0) := by
  unfold ProductNode2341
  rw [ProductNode2340Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 76301874 860588930 1535903117 1019544619 0 0 0 0 76301875 860588930 1535903117 1019544619 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2341Value
def ProductNode2342 : WideExact := ProductNode2338 ^ 0
theorem ProductNode2342Value : ProductNode2342 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2342
  rw [ProductNode2338Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2342Value
def ProductNode2343 : WideExact := ProductNode2338 ^ 1
theorem ProductNode2343Value : ProductNode2343 = (word 1616136201 0 0 0 0 0 0 0) := by
  unfold ProductNode2343
  have hp := ProductNode2342Value
  change (ProductNode2338) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2338Value] at hp
  rw [ProductNode2338Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1616136201 0 0 0 0 0 0 0 1616136201 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2343Value
def ProductNode2344 : WideExact := ProductNode2338 ^ 2
theorem ProductNode2344Value : ProductNode2344 = (word 1655419869 0 0 0 0 0 0 0) := by
  unfold ProductNode2344
  have hp := ProductNode2343Value
  change (ProductNode2338) ^ 1 = (word 1616136201 0 0 0 0 0 0 0) at hp
  rw [ProductNode2338Value] at hp
  rw [ProductNode2338Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1616136201 0 0 0 0 0 0 0 1616136201 0 0 0 0 0 0 0 1655419869 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2344Value
def ProductNode2345 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2344
theorem ProductNode2345Value : ProductNode2345 = (word 1163356091 0 0 0 0 0 0 0) := by
  unfold ProductNode2345
  rw [ProductNode2344Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1655419869 0 0 0 0 0 0 0 1163356091 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2345Value
def ProductNode2346 : WideExact := ProductNode2345 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2346Value : ProductNode2346 = (word 1163356090 0 0 0 0 0 0 0) := by
  unfold ProductNode2346
  rw [ProductNode2345Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1163356090 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1163356091 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2346Value
def ProductNode2347 : WideExact := ProductNode2346 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2347Value : ProductNode2347 = (word 1163356089 0 0 0 0 0 0 0) := by
  unfold ProductNode2347
  rw [ProductNode2346Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1163356089 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1163356090 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2347Value
def ProductNode2348 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode2347
theorem ProductNode2348Value : ProductNode2348 = (word 2145171110 1113048945 960208152 1923915414 0 0 0 0) := by
  unfold ProductNode2348
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode2347Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 1163356089 0 0 0 0 0 0 0 2145171110 1113048945 960208152 1923915414 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2348Value
def ProductNode2349 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2348
theorem ProductNode2349Value : ProductNode2349 = (word 2145171111 1113048945 960208152 1923915414 0 0 0 0) := by
  unfold ProductNode2349
  rw [ProductNode2348Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2145171110 1113048945 960208152 1923915414 0 0 0 0 2145171111 1113048945 960208152 1923915414 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2349Value
def ProductNode2350 : WideExact := ProductNode2346 ^ 0
theorem ProductNode2350Value : ProductNode2350 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2350
  rw [ProductNode2346Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2350Value
def ProductNode2351 : WideExact := ProductNode2346 ^ 1
theorem ProductNode2351Value : ProductNode2351 = (word 1163356090 0 0 0 0 0 0 0) := by
  unfold ProductNode2351
  have hp := ProductNode2350Value
  change (ProductNode2346) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2346Value] at hp
  rw [ProductNode2346Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1163356090 0 0 0 0 0 0 0 1163356090 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2351Value
def ProductNode2352 : WideExact := ProductNode2346 ^ 2
theorem ProductNode2352Value : ProductNode2352 = (word 335784616 0 0 0 0 0 0 0) := by
  unfold ProductNode2352
  have hp := ProductNode2351Value
  change (ProductNode2346) ^ 1 = (word 1163356090 0 0 0 0 0 0 0) at hp
  rw [ProductNode2346Value] at hp
  rw [ProductNode2346Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1163356090 0 0 0 0 0 0 0 1163356090 0 0 0 0 0 0 0 335784616 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2352Value
def ProductNode2353 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2352
theorem ProductNode2353Value : ProductNode2353 = (word 671569232 0 0 0 0 0 0 0) := by
  unfold ProductNode2353
  rw [ProductNode2352Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 335784616 0 0 0 0 0 0 0 671569232 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2353Value
def ProductNode2354 : WideExact := ProductNode2353 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2354Value : ProductNode2354 = (word 671569231 0 0 0 0 0 0 0) := by
  unfold ProductNode2354
  rw [ProductNode2353Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 671569231 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 671569232 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2354Value
def ProductNode2355 : WideExact := ProductNode2354 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2355Value : ProductNode2355 = (word 671569230 0 0 0 0 0 0 0) := by
  unfold ProductNode2355
  rw [ProductNode2354Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 671569230 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 671569231 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2355Value
def ProductNode2356 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode2355
theorem ProductNode2356Value : ProductNode2356 = (word 435284521 2140265528 1834532623 1154419318 0 0 0 0) := by
  unfold ProductNode2356
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode2355Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 671569230 0 0 0 0 0 0 0 435284521 2140265528 1834532623 1154419318 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2356Value
def ProductNode2357 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2356
theorem ProductNode2357Value : ProductNode2357 = (word 435284522 2140265528 1834532623 1154419318 0 0 0 0) := by
  unfold ProductNode2357
  rw [ProductNode2356Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 435284521 2140265528 1834532623 1154419318 0 0 0 0 435284522 2140265528 1834532623 1154419318 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2357Value
def ProductNode2358 : WideExact := ProductNode2354 ^ 0
theorem ProductNode2358Value : ProductNode2358 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2358
  rw [ProductNode2354Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2358Value
def ProductNode2359 : WideExact := ProductNode2354 ^ 1
theorem ProductNode2359Value : ProductNode2359 = (word 671569231 0 0 0 0 0 0 0) := by
  unfold ProductNode2359
  have hp := ProductNode2358Value
  change (ProductNode2354) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2354Value] at hp
  rw [ProductNode2354Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 671569231 0 0 0 0 0 0 0 671569231 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2359Value
def ProductNode2360 : WideExact := ProductNode2354 ^ 2
theorem ProductNode2360Value : ProductNode2360 = (word 54797342 0 0 0 0 0 0 0) := by
  unfold ProductNode2360
  have hp := ProductNode2359Value
  change (ProductNode2354) ^ 1 = (word 671569231 0 0 0 0 0 0 0) at hp
  rw [ProductNode2354Value] at hp
  rw [ProductNode2354Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 671569231 0 0 0 0 0 0 0 671569231 0 0 0 0 0 0 0 54797342 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2360Value
def ProductNode2361 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2360
theorem ProductNode2361Value : ProductNode2361 = (word 109594684 0 0 0 0 0 0 0) := by
  unfold ProductNode2361
  rw [ProductNode2360Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 54797342 0 0 0 0 0 0 0 109594684 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2361Value
def ProductNode2362 : WideExact := ProductNode2361 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2362Value : ProductNode2362 = (word 109594683 0 0 0 0 0 0 0) := by
  unfold ProductNode2362
  rw [ProductNode2361Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 109594683 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 109594684 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2362Value
def ProductNode2363 : WideExact := ProductNode2362 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2363Value : ProductNode2363 = (word 109594682 0 0 0 0 0 0 0) := by
  unfold ProductNode2363
  rw [ProductNode2362Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 109594682 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 109594683 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2363Value
def ProductNode2364 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode2363
theorem ProductNode2364Value : ProductNode2364 = (word 2061217841 1807019090 1266680867 1243509458 0 0 0 0) := by
  unfold ProductNode2364
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode2363Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 109594682 0 0 0 0 0 0 0 2061217841 1807019090 1266680867 1243509458 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2364Value
def ProductNode2365 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2364
theorem ProductNode2365Value : ProductNode2365 = (word 2061217842 1807019090 1266680867 1243509458 0 0 0 0) := by
  unfold ProductNode2365
  rw [ProductNode2364Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2061217841 1807019090 1266680867 1243509458 0 0 0 0 2061217842 1807019090 1266680867 1243509458 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2365Value
def ProductNode2366 : WideExact := ProductNode2362 ^ 0
theorem ProductNode2366Value : ProductNode2366 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2366
  rw [ProductNode2362Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2366Value
def ProductNode2367 : WideExact := ProductNode2362 ^ 1
theorem ProductNode2367Value : ProductNode2367 = (word 109594683 0 0 0 0 0 0 0) := by
  unfold ProductNode2367
  have hp := ProductNode2366Value
  change (ProductNode2362) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2362Value] at hp
  rw [ProductNode2362Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 109594683 0 0 0 0 0 0 0 109594683 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2367Value
def ProductNode2368 : WideExact := ProductNode2362 ^ 2
theorem ProductNode2368Value : ProductNode2368 = (word 392598904 0 0 0 0 0 0 0) := by
  unfold ProductNode2368
  have hp := ProductNode2367Value
  change (ProductNode2362) ^ 1 = (word 109594683 0 0 0 0 0 0 0) at hp
  rw [ProductNode2362Value] at hp
  rw [ProductNode2362Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 109594683 0 0 0 0 0 0 0 109594683 0 0 0 0 0 0 0 392598904 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2368Value
def ProductNode2369 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2368
theorem ProductNode2369Value : ProductNode2369 = (word 785197808 0 0 0 0 0 0 0) := by
  unfold ProductNode2369
  rw [ProductNode2368Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 392598904 0 0 0 0 0 0 0 785197808 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2369Value
def ProductNode2370 : WideExact := ProductNode2369 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2370Value : ProductNode2370 = (word 785197807 0 0 0 0 0 0 0) := by
  unfold ProductNode2370
  rw [ProductNode2369Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 785197807 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 785197808 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2370Value
def ProductNode2371 : WideExact := ProductNode2370 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2371Value : ProductNode2371 = (word 785197806 0 0 0 0 0 0 0) := by
  unfold ProductNode2371
  rw [ProductNode2370Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 785197806 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 785197807 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2371Value
def ProductNode2372 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode2371
theorem ProductNode2372Value : ProductNode2372 = (word 706819857 115925940 126327088 1829596642 0 0 0 0) := by
  unfold ProductNode2372
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode2371Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 785197806 0 0 0 0 0 0 0 706819857 115925940 126327088 1829596642 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2372Value
def ProductNode2373 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2372
theorem ProductNode2373Value : ProductNode2373 = (word 706819858 115925940 126327088 1829596642 0 0 0 0) := by
  unfold ProductNode2373
  rw [ProductNode2372Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 706819857 115925940 126327088 1829596642 0 0 0 0 706819858 115925940 126327088 1829596642 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2373Value
def ProductNode2374 : WideExact := ProductNode2370 ^ 0
theorem ProductNode2374Value : ProductNode2374 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2374
  rw [ProductNode2370Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2374Value
def ProductNode2375 : WideExact := ProductNode2370 ^ 1
theorem ProductNode2375Value : ProductNode2375 = (word 785197807 0 0 0 0 0 0 0) := by
  unfold ProductNode2375
  have hp := ProductNode2374Value
  change (ProductNode2370) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2370Value] at hp
  rw [ProductNode2370Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 785197807 0 0 0 0 0 0 0 785197807 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2375Value
def ProductNode2376 : WideExact := ProductNode2370 ^ 2
theorem ProductNode2376Value : ProductNode2376 = (word 1058409176 0 0 0 0 0 0 0) := by
  unfold ProductNode2376
  have hp := ProductNode2375Value
  change (ProductNode2370) ^ 1 = (word 785197807 0 0 0 0 0 0 0) at hp
  rw [ProductNode2370Value] at hp
  rw [ProductNode2370Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 785197807 0 0 0 0 0 0 0 785197807 0 0 0 0 0 0 0 1058409176 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2376Value
def ProductNode2377 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2376
theorem ProductNode2377Value : ProductNode2377 = (word 2116818352 0 0 0 0 0 0 0) := by
  unfold ProductNode2377
  rw [ProductNode2376Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1058409176 0 0 0 0 0 0 0 2116818352 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2377Value
def ProductNode2378 : WideExact := ProductNode2377 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2378Value : ProductNode2378 = (word 2116818351 0 0 0 0 0 0 0) := by
  unfold ProductNode2378
  rw [ProductNode2377Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 2116818351 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2116818352 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2378Value
def ProductNode2379 : WideExact := ProductNode2378 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2379Value : ProductNode2379 = (word 2116818350 0 0 0 0 0 0 0) := by
  unfold ProductNode2379
  rw [ProductNode2378Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 2116818350 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2116818351 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2379Value
def ProductNode2380 : WideExact := (LiteralOpeningView.eK Final05Point) * ProductNode2379
theorem ProductNode2380Value : ProductNode2380 = (word 634082497 1856115915 826041190 591018954 0 0 0 0) := by
  unfold ProductNode2380
  rw [show (LiteralOpeningView.eK Final05Point) = (word 639854340 1505613629 721457992 715650501 0 0 0 0) from rfl]
  rw [ProductNode2379Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 2116818350 0 0 0 0 0 0 0 634082497 1856115915 826041190 591018954 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2380Value
def ProductNode2381 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2380
theorem ProductNode2381Value : ProductNode2381 = (word 634082498 1856115915 826041190 591018954 0 0 0 0) := by
  unfold ProductNode2381
  rw [ProductNode2380Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 634082497 1856115915 826041190 591018954 0 0 0 0 634082498 1856115915 826041190 591018954 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2381Value
def ProductNode2382 : WideExact := ProductNode2378 ^ 0
theorem ProductNode2382Value : ProductNode2382 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2382
  rw [ProductNode2378Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2382Value
def ProductNode2383 : WideExact := ProductNode2378 ^ 1
theorem ProductNode2383Value : ProductNode2383 = (word 2116818351 0 0 0 0 0 0 0) := by
  unfold ProductNode2383
  have hp := ProductNode2382Value
  change (ProductNode2378) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2378Value] at hp
  rw [ProductNode2378Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2116818351 0 0 0 0 0 0 0 2116818351 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2383Value
def ProductNode2384 : WideExact := ProductNode2378 ^ 2
theorem ProductNode2384Value : ProductNode2384 = (word 912066433 0 0 0 0 0 0 0) := by
  unfold ProductNode2384
  have hp := ProductNode2383Value
  change (ProductNode2378) ^ 1 = (word 2116818351 0 0 0 0 0 0 0) at hp
  rw [ProductNode2378Value] at hp
  rw [ProductNode2378Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 2116818351 0 0 0 0 0 0 0 2116818351 0 0 0 0 0 0 0 912066433 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2384Value
def ProductNode2385 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2384
theorem ProductNode2385Value : ProductNode2385 = (word 1824132866 0 0 0 0 0 0 0) := by
  unfold ProductNode2385
  rw [ProductNode2384Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 912066433 0 0 0 0 0 0 0 1824132866 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2385Value
def ProductNode2386 : WideExact := ProductNode2385 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2386Value : ProductNode2386 = (word 1824132865 0 0 0 0 0 0 0) := by
  unfold ProductNode2386
  rw [ProductNode2385Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1824132865 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1824132866 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2386Value
def ProductNode2387 : WideExact := ProductNode2381 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode2387Value : ProductNode2387 = (word 634082498 1856115915 826041190 591018954 0 0 0 0) := by
  unfold ProductNode2387
  rw [ProductNode2381Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode2387Value
def ProductNode2388 : WideExact := ProductNode2373 * ProductNode2387
theorem ProductNode2388Value : ProductNode2388 = (word 824731797 129452298 1272256211 659123583 0 0 0 0) := by
  unfold ProductNode2388
  rw [ProductNode2373Value,ProductNode2387Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 706819858 115925940 126327088 1829596642 0 0 0 0 634082498 1856115915 826041190 591018954 0 0 0 0 824731797 129452298 1272256211 659123583 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2388Value
def ProductNode2389 : WideExact := ProductNode2365 * ProductNode2388
theorem ProductNode2389Value : ProductNode2389 = (word 554284934 1318683463 820773701 1540731945 0 0 0 0) := by
  unfold ProductNode2389
  rw [ProductNode2365Value,ProductNode2388Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2061217842 1807019090 1266680867 1243509458 0 0 0 0 824731797 129452298 1272256211 659123583 0 0 0 0 554284934 1318683463 820773701 1540731945 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2389Value
def ProductNode2390 : WideExact := ProductNode2357 * ProductNode2389
theorem ProductNode2390Value : ProductNode2390 = (word 791708263 1431400918 712885758 1333433507 0 0 0 0) := by
  unfold ProductNode2390
  rw [ProductNode2357Value,ProductNode2389Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 435284522 2140265528 1834532623 1154419318 0 0 0 0 554284934 1318683463 820773701 1540731945 0 0 0 0 791708263 1431400918 712885758 1333433507 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2390Value
def ProductNode2391 : WideExact := ProductNode2349 * ProductNode2390
theorem ProductNode2391Value : ProductNode2391 = (word 1462911373 245734191 1282760263 3020278 0 0 0 0) := by
  unfold ProductNode2391
  rw [ProductNode2349Value,ProductNode2390Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2145171111 1113048945 960208152 1923915414 0 0 0 0 791708263 1431400918 712885758 1333433507 0 0 0 0 1462911373 245734191 1282760263 3020278 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2391Value
def ProductNode2392 : WideExact := ProductNode2341 * ProductNode2391
theorem ProductNode2392Value : ProductNode2392 = (word 949567233 1438274145 676230795 1841215871 0 0 0 0) := by
  unfold ProductNode2392
  rw [ProductNode2341Value,ProductNode2391Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 76301875 860588930 1535903117 1019544619 0 0 0 0 1462911373 245734191 1282760263 3020278 0 0 0 0 949567233 1438274145 676230795 1841215871 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2392Value
def ProductNode2393 : WideExact := (word 1101401237 0 0 0 0 0 0 0) ^ 0
theorem ProductNode2393Value : ProductNode2393 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2393
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2393Value
def ProductNode2394 : WideExact := (word 1101401237 0 0 0 0 0 0 0) ^ 1
theorem ProductNode2394Value : ProductNode2394 = (word 1101401237 0 0 0 0 0 0 0) := by
  unfold ProductNode2394
  have hp := ProductNode2393Value
  change ((word 1101401237 0 0 0 0 0 0 0)) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 1101401237 0 0 0 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1101401237 0 0 0 0 0 0 0 1101401237 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2394Value
def ProductNode2395 : WideExact := (word 1101401237 0 0 0 0 0 0 0) ^ 2
theorem ProductNode2395Value : ProductNode2395 = (word 495307497 0 0 0 0 0 0 0) := by
  unfold ProductNode2395
  have hp := ProductNode2394Value
  change ((word 1101401237 0 0 0 0 0 0 0)) ^ 1 = (word 1101401237 0 0 0 0 0 0 0) at hp
  change (word 1101401237 0 0 0 0 0 0 0) ^ 1 = (word 1101401237 0 0 0 0 0 0 0) at hp
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1101401237 0 0 0 0 0 0 0 1101401237 0 0 0 0 0 0 0 495307497 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2395Value
def ProductNode2396 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2395
theorem ProductNode2396Value : ProductNode2396 = (word 990614994 0 0 0 0 0 0 0) := by
  unfold ProductNode2396
  rw [ProductNode2395Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 495307497 0 0 0 0 0 0 0 990614994 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2396Value
def ProductNode2397 : WideExact := ProductNode2396 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2397Value : ProductNode2397 = (word 990614993 0 0 0 0 0 0 0) := by
  unfold ProductNode2397
  rw [ProductNode2396Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 990614993 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 990614994 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2397Value
def ProductNode2398 : WideExact := ProductNode2397 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2398Value : ProductNode2398 = (word 990614992 0 0 0 0 0 0 0) := by
  unfold ProductNode2398
  rw [ProductNode2397Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 990614992 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 990614993 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2398Value
def ProductNode2399 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode2398
theorem ProductNode2399Value : ProductNode2399 = (word 1434312752 810348567 701350846 1711598249 0 0 0 0) := by
  unfold ProductNode2399
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode2398Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 990614992 0 0 0 0 0 0 0 1434312752 810348567 701350846 1711598249 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2399Value
end AspisRefine.PinnedArithmetic
