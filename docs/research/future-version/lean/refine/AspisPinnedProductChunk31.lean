import AspisPinnedProductChunk30
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1
def ProductNode2325 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2324
theorem ProductNode2325Value : ProductNode2325 = (word 1616136202 0 0 0 0 0 0 0) := by
  unfold ProductNode2325
  rw [ProductNode2324Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 808068101 0 0 0 0 0 0 0 1616136202 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2325Value
def ProductNode2326 : WideExact := ProductNode2325 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2326Value : ProductNode2326 = (word 1616136201 0 0 0 0 0 0 0) := by
  unfold ProductNode2326
  rw [ProductNode2325Value]
  exact product_sub (word 1616136202 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1616136201 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1616136201 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1616136202 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2326Value
def ProductNode2327 : WideExact := ProductNode2326 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2327Value : ProductNode2327 = (word 1616136200 0 0 0 0 0 0 0) := by
  unfold ProductNode2327
  rw [ProductNode2326Value]
  exact product_sub (word 1616136201 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1616136200 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1616136200 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1616136201 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2327Value
def ProductNode2328 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode2327
theorem ProductNode2328Value : ProductNode2328 = (word 76301874 860588930 1535903117 1019544619 0 0 0 0) := by
  unfold ProductNode2328
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode2327Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 1616136200 0 0 0 0 0 0 0 76301874 860588930 1535903117 1019544619 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2328Value
def ProductNode2329 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2328
theorem ProductNode2329Value : ProductNode2329 = (word 76301875 860588930 1535903117 1019544619 0 0 0 0) := by
  unfold ProductNode2329
  rw [ProductNode2328Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 76301874 860588930 1535903117 1019544619 0 0 0 0 76301875 860588930 1535903117 1019544619 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2329Value
def ProductNode2330 : WideExact := ProductNode2326 ^ 0
theorem ProductNode2330Value : ProductNode2330 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2330
  rw [ProductNode2326Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2330Value
def ProductNode2331 : WideExact := ProductNode2326 ^ 1
theorem ProductNode2331Value : ProductNode2331 = (word 1616136201 0 0 0 0 0 0 0) := by
  unfold ProductNode2331
  have hp := ProductNode2330Value
  change (ProductNode2326) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2326Value] at hp
  rw [ProductNode2326Value]
  exact product_power (word 1616136201 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1616136201 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1616136201 0 0 0 0 0 0 0 1616136201 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2331Value
def ProductNode2332 : WideExact := ProductNode2326 ^ 2
theorem ProductNode2332Value : ProductNode2332 = (word 1655419869 0 0 0 0 0 0 0) := by
  unfold ProductNode2332
  have hp := ProductNode2331Value
  change (ProductNode2326) ^ 1 = (word 1616136201 0 0 0 0 0 0 0) at hp
  rw [ProductNode2326Value] at hp
  rw [ProductNode2326Value]
  exact product_power (word 1616136201 0 0 0 0 0 0 0) (word 1616136201 0 0 0 0 0 0 0) (word 1655419869 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1616136201 0 0 0 0 0 0 0 1616136201 0 0 0 0 0 0 0 1655419869 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2332Value
def ProductNode2333 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2332
theorem ProductNode2333Value : ProductNode2333 = (word 1163356091 0 0 0 0 0 0 0) := by
  unfold ProductNode2333
  rw [ProductNode2332Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1655419869 0 0 0 0 0 0 0 1163356091 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2333Value
def ProductNode2334 : WideExact := ProductNode2333 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2334Value : ProductNode2334 = (word 1163356090 0 0 0 0 0 0 0) := by
  unfold ProductNode2334
  rw [ProductNode2333Value]
  exact product_sub (word 1163356091 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1163356090 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1163356090 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1163356091 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2334Value
def ProductNode2335 : WideExact := ProductNode2334 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2335Value : ProductNode2335 = (word 1163356089 0 0 0 0 0 0 0) := by
  unfold ProductNode2335
  rw [ProductNode2334Value]
  exact product_sub (word 1163356090 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1163356089 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1163356089 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1163356090 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2335Value
def ProductNode2336 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode2335
theorem ProductNode2336Value : ProductNode2336 = (word 2145171110 1113048945 960208152 1923915414 0 0 0 0) := by
  unfold ProductNode2336
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode2335Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 1163356089 0 0 0 0 0 0 0 2145171110 1113048945 960208152 1923915414 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2336Value
def ProductNode2337 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2336
theorem ProductNode2337Value : ProductNode2337 = (word 2145171111 1113048945 960208152 1923915414 0 0 0 0) := by
  unfold ProductNode2337
  rw [ProductNode2336Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2145171110 1113048945 960208152 1923915414 0 0 0 0 2145171111 1113048945 960208152 1923915414 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2337Value
def ProductNode2338 : WideExact := ProductNode2334 ^ 0
theorem ProductNode2338Value : ProductNode2338 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2338
  rw [ProductNode2334Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2338Value
def ProductNode2339 : WideExact := ProductNode2334 ^ 1
theorem ProductNode2339Value : ProductNode2339 = (word 1163356090 0 0 0 0 0 0 0) := by
  unfold ProductNode2339
  have hp := ProductNode2338Value
  change (ProductNode2334) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2334Value] at hp
  rw [ProductNode2334Value]
  exact product_power (word 1163356090 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1163356090 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1163356090 0 0 0 0 0 0 0 1163356090 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2339Value
def ProductNode2340 : WideExact := ProductNode2334 ^ 2
theorem ProductNode2340Value : ProductNode2340 = (word 335784616 0 0 0 0 0 0 0) := by
  unfold ProductNode2340
  have hp := ProductNode2339Value
  change (ProductNode2334) ^ 1 = (word 1163356090 0 0 0 0 0 0 0) at hp
  rw [ProductNode2334Value] at hp
  rw [ProductNode2334Value]
  exact product_power (word 1163356090 0 0 0 0 0 0 0) (word 1163356090 0 0 0 0 0 0 0) (word 335784616 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1163356090 0 0 0 0 0 0 0 1163356090 0 0 0 0 0 0 0 335784616 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2340Value
def ProductNode2341 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2340
theorem ProductNode2341Value : ProductNode2341 = (word 671569232 0 0 0 0 0 0 0) := by
  unfold ProductNode2341
  rw [ProductNode2340Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 335784616 0 0 0 0 0 0 0 671569232 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2341Value
def ProductNode2342 : WideExact := ProductNode2341 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2342Value : ProductNode2342 = (word 671569231 0 0 0 0 0 0 0) := by
  unfold ProductNode2342
  rw [ProductNode2341Value]
  exact product_sub (word 671569232 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 671569231 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 671569231 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 671569232 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2342Value
def ProductNode2343 : WideExact := ProductNode2342 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2343Value : ProductNode2343 = (word 671569230 0 0 0 0 0 0 0) := by
  unfold ProductNode2343
  rw [ProductNode2342Value]
  exact product_sub (word 671569231 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 671569230 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 671569230 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 671569231 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2343Value
def ProductNode2344 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode2343
theorem ProductNode2344Value : ProductNode2344 = (word 435284521 2140265528 1834532623 1154419318 0 0 0 0) := by
  unfold ProductNode2344
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode2343Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 671569230 0 0 0 0 0 0 0 435284521 2140265528 1834532623 1154419318 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2344Value
def ProductNode2345 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2344
theorem ProductNode2345Value : ProductNode2345 = (word 435284522 2140265528 1834532623 1154419318 0 0 0 0) := by
  unfold ProductNode2345
  rw [ProductNode2344Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 435284521 2140265528 1834532623 1154419318 0 0 0 0 435284522 2140265528 1834532623 1154419318 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2345Value
def ProductNode2346 : WideExact := ProductNode2342 ^ 0
theorem ProductNode2346Value : ProductNode2346 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2346
  rw [ProductNode2342Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2346Value
def ProductNode2347 : WideExact := ProductNode2342 ^ 1
theorem ProductNode2347Value : ProductNode2347 = (word 671569231 0 0 0 0 0 0 0) := by
  unfold ProductNode2347
  have hp := ProductNode2346Value
  change (ProductNode2342) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2342Value] at hp
  rw [ProductNode2342Value]
  exact product_power (word 671569231 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 671569231 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 671569231 0 0 0 0 0 0 0 671569231 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2347Value
def ProductNode2348 : WideExact := ProductNode2342 ^ 2
theorem ProductNode2348Value : ProductNode2348 = (word 54797342 0 0 0 0 0 0 0) := by
  unfold ProductNode2348
  have hp := ProductNode2347Value
  change (ProductNode2342) ^ 1 = (word 671569231 0 0 0 0 0 0 0) at hp
  rw [ProductNode2342Value] at hp
  rw [ProductNode2342Value]
  exact product_power (word 671569231 0 0 0 0 0 0 0) (word 671569231 0 0 0 0 0 0 0) (word 54797342 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 671569231 0 0 0 0 0 0 0 671569231 0 0 0 0 0 0 0 54797342 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2348Value
def ProductNode2349 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2348
theorem ProductNode2349Value : ProductNode2349 = (word 109594684 0 0 0 0 0 0 0) := by
  unfold ProductNode2349
  rw [ProductNode2348Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 54797342 0 0 0 0 0 0 0 109594684 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2349Value
def ProductNode2350 : WideExact := ProductNode2349 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2350Value : ProductNode2350 = (word 109594683 0 0 0 0 0 0 0) := by
  unfold ProductNode2350
  rw [ProductNode2349Value]
  exact product_sub (word 109594684 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 109594683 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 109594683 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 109594684 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2350Value
def ProductNode2351 : WideExact := ProductNode2350 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2351Value : ProductNode2351 = (word 109594682 0 0 0 0 0 0 0) := by
  unfold ProductNode2351
  rw [ProductNode2350Value]
  exact product_sub (word 109594683 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 109594682 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 109594682 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 109594683 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2351Value
def ProductNode2352 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode2351
theorem ProductNode2352Value : ProductNode2352 = (word 2061217841 1807019090 1266680867 1243509458 0 0 0 0) := by
  unfold ProductNode2352
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode2351Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 109594682 0 0 0 0 0 0 0 2061217841 1807019090 1266680867 1243509458 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2352Value
def ProductNode2353 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2352
theorem ProductNode2353Value : ProductNode2353 = (word 2061217842 1807019090 1266680867 1243509458 0 0 0 0) := by
  unfold ProductNode2353
  rw [ProductNode2352Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2061217841 1807019090 1266680867 1243509458 0 0 0 0 2061217842 1807019090 1266680867 1243509458 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2353Value
def ProductNode2354 : WideExact := ProductNode2350 ^ 0
theorem ProductNode2354Value : ProductNode2354 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2354
  rw [ProductNode2350Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2354Value
def ProductNode2355 : WideExact := ProductNode2350 ^ 1
theorem ProductNode2355Value : ProductNode2355 = (word 109594683 0 0 0 0 0 0 0) := by
  unfold ProductNode2355
  have hp := ProductNode2354Value
  change (ProductNode2350) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2350Value] at hp
  rw [ProductNode2350Value]
  exact product_power (word 109594683 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 109594683 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 109594683 0 0 0 0 0 0 0 109594683 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2355Value
def ProductNode2356 : WideExact := ProductNode2350 ^ 2
theorem ProductNode2356Value : ProductNode2356 = (word 392598904 0 0 0 0 0 0 0) := by
  unfold ProductNode2356
  have hp := ProductNode2355Value
  change (ProductNode2350) ^ 1 = (word 109594683 0 0 0 0 0 0 0) at hp
  rw [ProductNode2350Value] at hp
  rw [ProductNode2350Value]
  exact product_power (word 109594683 0 0 0 0 0 0 0) (word 109594683 0 0 0 0 0 0 0) (word 392598904 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 109594683 0 0 0 0 0 0 0 109594683 0 0 0 0 0 0 0 392598904 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2356Value
def ProductNode2357 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2356
theorem ProductNode2357Value : ProductNode2357 = (word 785197808 0 0 0 0 0 0 0) := by
  unfold ProductNode2357
  rw [ProductNode2356Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 392598904 0 0 0 0 0 0 0 785197808 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2357Value
def ProductNode2358 : WideExact := ProductNode2357 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2358Value : ProductNode2358 = (word 785197807 0 0 0 0 0 0 0) := by
  unfold ProductNode2358
  rw [ProductNode2357Value]
  exact product_sub (word 785197808 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 785197807 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 785197807 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 785197808 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2358Value
def ProductNode2359 : WideExact := ProductNode2358 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2359Value : ProductNode2359 = (word 785197806 0 0 0 0 0 0 0) := by
  unfold ProductNode2359
  rw [ProductNode2358Value]
  exact product_sub (word 785197807 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 785197806 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 785197806 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 785197807 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2359Value
def ProductNode2360 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode2359
theorem ProductNode2360Value : ProductNode2360 = (word 706819857 115925940 126327088 1829596642 0 0 0 0) := by
  unfold ProductNode2360
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode2359Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 785197806 0 0 0 0 0 0 0 706819857 115925940 126327088 1829596642 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2360Value
def ProductNode2361 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2360
theorem ProductNode2361Value : ProductNode2361 = (word 706819858 115925940 126327088 1829596642 0 0 0 0) := by
  unfold ProductNode2361
  rw [ProductNode2360Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 706819857 115925940 126327088 1829596642 0 0 0 0 706819858 115925940 126327088 1829596642 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2361Value
def ProductNode2362 : WideExact := ProductNode2358 ^ 0
theorem ProductNode2362Value : ProductNode2362 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2362
  rw [ProductNode2358Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2362Value
def ProductNode2363 : WideExact := ProductNode2358 ^ 1
theorem ProductNode2363Value : ProductNode2363 = (word 785197807 0 0 0 0 0 0 0) := by
  unfold ProductNode2363
  have hp := ProductNode2362Value
  change (ProductNode2358) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2358Value] at hp
  rw [ProductNode2358Value]
  exact product_power (word 785197807 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 785197807 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 785197807 0 0 0 0 0 0 0 785197807 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2363Value
def ProductNode2364 : WideExact := ProductNode2358 ^ 2
theorem ProductNode2364Value : ProductNode2364 = (word 1058409176 0 0 0 0 0 0 0) := by
  unfold ProductNode2364
  have hp := ProductNode2363Value
  change (ProductNode2358) ^ 1 = (word 785197807 0 0 0 0 0 0 0) at hp
  rw [ProductNode2358Value] at hp
  rw [ProductNode2358Value]
  exact product_power (word 785197807 0 0 0 0 0 0 0) (word 785197807 0 0 0 0 0 0 0) (word 1058409176 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 785197807 0 0 0 0 0 0 0 785197807 0 0 0 0 0 0 0 1058409176 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2364Value
def ProductNode2365 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2364
theorem ProductNode2365Value : ProductNode2365 = (word 2116818352 0 0 0 0 0 0 0) := by
  unfold ProductNode2365
  rw [ProductNode2364Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1058409176 0 0 0 0 0 0 0 2116818352 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2365Value
def ProductNode2366 : WideExact := ProductNode2365 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2366Value : ProductNode2366 = (word 2116818351 0 0 0 0 0 0 0) := by
  unfold ProductNode2366
  rw [ProductNode2365Value]
  exact product_sub (word 2116818352 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 2116818351 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 2116818351 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2116818352 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2366Value
def ProductNode2367 : WideExact := ProductNode2366 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2367Value : ProductNode2367 = (word 2116818350 0 0 0 0 0 0 0) := by
  unfold ProductNode2367
  rw [ProductNode2366Value]
  exact product_sub (word 2116818351 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 2116818350 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 2116818350 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2116818351 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2367Value
def ProductNode2368 : WideExact := (LiteralOpeningView.eK Final05Point) * ProductNode2367
theorem ProductNode2368Value : ProductNode2368 = (word 634082497 1856115915 826041190 591018954 0 0 0 0) := by
  unfold ProductNode2368
  rw [show (LiteralOpeningView.eK Final05Point) = (word 639854340 1505613629 721457992 715650501 0 0 0 0) from rfl]
  rw [ProductNode2367Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 2116818350 0 0 0 0 0 0 0 634082497 1856115915 826041190 591018954 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2368Value
def ProductNode2369 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2368
theorem ProductNode2369Value : ProductNode2369 = (word 634082498 1856115915 826041190 591018954 0 0 0 0) := by
  unfold ProductNode2369
  rw [ProductNode2368Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 634082497 1856115915 826041190 591018954 0 0 0 0 634082498 1856115915 826041190 591018954 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2369Value
def ProductNode2370 : WideExact := ProductNode2366 ^ 0
theorem ProductNode2370Value : ProductNode2370 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2370
  rw [ProductNode2366Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2370Value
def ProductNode2371 : WideExact := ProductNode2366 ^ 1
theorem ProductNode2371Value : ProductNode2371 = (word 2116818351 0 0 0 0 0 0 0) := by
  unfold ProductNode2371
  have hp := ProductNode2370Value
  change (ProductNode2366) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2366Value] at hp
  rw [ProductNode2366Value]
  exact product_power (word 2116818351 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 2116818351 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2116818351 0 0 0 0 0 0 0 2116818351 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2371Value
def ProductNode2372 : WideExact := ProductNode2366 ^ 2
theorem ProductNode2372Value : ProductNode2372 = (word 912066433 0 0 0 0 0 0 0) := by
  unfold ProductNode2372
  have hp := ProductNode2371Value
  change (ProductNode2366) ^ 1 = (word 2116818351 0 0 0 0 0 0 0) at hp
  rw [ProductNode2366Value] at hp
  rw [ProductNode2366Value]
  exact product_power (word 2116818351 0 0 0 0 0 0 0) (word 2116818351 0 0 0 0 0 0 0) (word 912066433 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2116818351 0 0 0 0 0 0 0 2116818351 0 0 0 0 0 0 0 912066433 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2372Value
def ProductNode2373 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2372
theorem ProductNode2373Value : ProductNode2373 = (word 1824132866 0 0 0 0 0 0 0) := by
  unfold ProductNode2373
  rw [ProductNode2372Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 912066433 0 0 0 0 0 0 0 1824132866 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2373Value
def ProductNode2374 : WideExact := ProductNode2373 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2374Value : ProductNode2374 = (word 1824132865 0 0 0 0 0 0 0) := by
  unfold ProductNode2374
  rw [ProductNode2373Value]
  exact product_sub (word 1824132866 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1824132865 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1824132865 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1824132866 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2374Value
def ProductNode2375 : WideExact := ProductNode2369 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode2375Value : ProductNode2375 = (word 634082498 1856115915 826041190 591018954 0 0 0 0) := by
  unfold ProductNode2375
  rw [ProductNode2369Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode2375Value
def ProductNode2376 : WideExact := ProductNode2361 * ProductNode2375
theorem ProductNode2376Value : ProductNode2376 = (word 824731797 129452298 1272256211 659123583 0 0 0 0) := by
  unfold ProductNode2376
  rw [ProductNode2361Value,ProductNode2375Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 706819858 115925940 126327088 1829596642 0 0 0 0 634082498 1856115915 826041190 591018954 0 0 0 0 824731797 129452298 1272256211 659123583 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2376Value
def ProductNode2377 : WideExact := ProductNode2353 * ProductNode2376
theorem ProductNode2377Value : ProductNode2377 = (word 554284934 1318683463 820773701 1540731945 0 0 0 0) := by
  unfold ProductNode2377
  rw [ProductNode2353Value,ProductNode2376Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2061217842 1807019090 1266680867 1243509458 0 0 0 0 824731797 129452298 1272256211 659123583 0 0 0 0 554284934 1318683463 820773701 1540731945 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2377Value
def ProductNode2378 : WideExact := ProductNode2345 * ProductNode2377
theorem ProductNode2378Value : ProductNode2378 = (word 791708263 1431400918 712885758 1333433507 0 0 0 0) := by
  unfold ProductNode2378
  rw [ProductNode2345Value,ProductNode2377Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 435284522 2140265528 1834532623 1154419318 0 0 0 0 554284934 1318683463 820773701 1540731945 0 0 0 0 791708263 1431400918 712885758 1333433507 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2378Value
def ProductNode2379 : WideExact := ProductNode2337 * ProductNode2378
theorem ProductNode2379Value : ProductNode2379 = (word 1462911373 245734191 1282760263 3020278 0 0 0 0) := by
  unfold ProductNode2379
  rw [ProductNode2337Value,ProductNode2378Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2145171111 1113048945 960208152 1923915414 0 0 0 0 791708263 1431400918 712885758 1333433507 0 0 0 0 1462911373 245734191 1282760263 3020278 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2379Value
def ProductNode2380 : WideExact := ProductNode2329 * ProductNode2379
theorem ProductNode2380Value : ProductNode2380 = (word 949567233 1438274145 676230795 1841215871 0 0 0 0) := by
  unfold ProductNode2380
  rw [ProductNode2329Value,ProductNode2379Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 76301875 860588930 1535903117 1019544619 0 0 0 0 1462911373 245734191 1282760263 3020278 0 0 0 0 949567233 1438274145 676230795 1841215871 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2380Value
def ProductNode2381 : WideExact := (word 1101401237 0 0 0 0 0 0 0) ^ 0
theorem ProductNode2381Value : ProductNode2381 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2381
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2381Value
def ProductNode2382 : WideExact := (word 1101401237 0 0 0 0 0 0 0) ^ 1
theorem ProductNode2382Value : ProductNode2382 = (word 1101401237 0 0 0 0 0 0 0) := by
  unfold ProductNode2382
  have hp := ProductNode2381Value
  change ((word 1101401237 0 0 0 0 0 0 0)) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 1101401237 0 0 0 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  exact product_power (word 1101401237 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1101401237 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1101401237 0 0 0 0 0 0 0 1101401237 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2382Value
def ProductNode2383 : WideExact := (word 1101401237 0 0 0 0 0 0 0) ^ 2
theorem ProductNode2383Value : ProductNode2383 = (word 495307497 0 0 0 0 0 0 0) := by
  unfold ProductNode2383
  have hp := ProductNode2382Value
  change ((word 1101401237 0 0 0 0 0 0 0)) ^ 1 = (word 1101401237 0 0 0 0 0 0 0) at hp
  change (word 1101401237 0 0 0 0 0 0 0) ^ 1 = (word 1101401237 0 0 0 0 0 0 0) at hp
  exact product_power (word 1101401237 0 0 0 0 0 0 0) (word 1101401237 0 0 0 0 0 0 0) (word 495307497 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1101401237 0 0 0 0 0 0 0 1101401237 0 0 0 0 0 0 0 495307497 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2383Value
def ProductNode2384 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2383
theorem ProductNode2384Value : ProductNode2384 = (word 990614994 0 0 0 0 0 0 0) := by
  unfold ProductNode2384
  rw [ProductNode2383Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 495307497 0 0 0 0 0 0 0 990614994 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2384Value
def ProductNode2385 : WideExact := ProductNode2384 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2385Value : ProductNode2385 = (word 990614993 0 0 0 0 0 0 0) := by
  unfold ProductNode2385
  rw [ProductNode2384Value]
  exact product_sub (word 990614994 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 990614993 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 990614993 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 990614994 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2385Value
def ProductNode2386 : WideExact := ProductNode2385 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2386Value : ProductNode2386 = (word 990614992 0 0 0 0 0 0 0) := by
  unfold ProductNode2386
  rw [ProductNode2385Value]
  exact product_sub (word 990614993 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 990614992 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 990614992 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 990614993 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2386Value
def ProductNode2387 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode2386
theorem ProductNode2387Value : ProductNode2387 = (word 1434312752 810348567 701350846 1711598249 0 0 0 0) := by
  unfold ProductNode2387
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode2386Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 990614992 0 0 0 0 0 0 0 1434312752 810348567 701350846 1711598249 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2387Value
def ProductNode2388 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2387
theorem ProductNode2388Value : ProductNode2388 = (word 1434312753 810348567 701350846 1711598249 0 0 0 0) := by
  unfold ProductNode2388
  rw [ProductNode2387Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1434312752 810348567 701350846 1711598249 0 0 0 0 1434312753 810348567 701350846 1711598249 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2388Value
def ProductNode2389 : WideExact := ProductNode2385 ^ 0
theorem ProductNode2389Value : ProductNode2389 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2389
  rw [ProductNode2385Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2389Value
def ProductNode2390 : WideExact := ProductNode2385 ^ 1
theorem ProductNode2390Value : ProductNode2390 = (word 990614993 0 0 0 0 0 0 0) := by
  unfold ProductNode2390
  have hp := ProductNode2389Value
  change (ProductNode2385) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2385Value] at hp
  rw [ProductNode2385Value]
  exact product_power (word 990614993 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 990614993 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 990614993 0 0 0 0 0 0 0 990614993 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2390Value
def ProductNode2391 : WideExact := ProductNode2385 ^ 2
theorem ProductNode2391Value : ProductNode2391 = (word 685745098 0 0 0 0 0 0 0) := by
  unfold ProductNode2391
  have hp := ProductNode2390Value
  change (ProductNode2385) ^ 1 = (word 990614993 0 0 0 0 0 0 0) at hp
  rw [ProductNode2385Value] at hp
  rw [ProductNode2385Value]
  exact product_power (word 990614993 0 0 0 0 0 0 0) (word 990614993 0 0 0 0 0 0 0) (word 685745098 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 990614993 0 0 0 0 0 0 0 990614993 0 0 0 0 0 0 0 685745098 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2391Value
def ProductNode2392 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2391
theorem ProductNode2392Value : ProductNode2392 = (word 1371490196 0 0 0 0 0 0 0) := by
  unfold ProductNode2392
  rw [ProductNode2391Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 685745098 0 0 0 0 0 0 0 1371490196 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2392Value
def ProductNode2393 : WideExact := ProductNode2392 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2393Value : ProductNode2393 = (word 1371490195 0 0 0 0 0 0 0) := by
  unfold ProductNode2393
  rw [ProductNode2392Value]
  exact product_sub (word 1371490196 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1371490195 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1371490195 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1371490196 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2393Value
def ProductNode2394 : WideExact := ProductNode2393 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2394Value : ProductNode2394 = (word 1371490194 0 0 0 0 0 0 0) := by
  unfold ProductNode2394
  rw [ProductNode2393Value]
  exact product_sub (word 1371490195 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1371490194 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1371490194 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1371490195 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2394Value
def ProductNode2395 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode2394
theorem ProductNode2395Value : ProductNode2395 = (word 465672268 1903226685 1139520818 1485673647 0 0 0 0) := by
  unfold ProductNode2395
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode2394Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 1371490194 0 0 0 0 0 0 0 465672268 1903226685 1139520818 1485673647 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2395Value
def ProductNode2396 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2395
theorem ProductNode2396Value : ProductNode2396 = (word 465672269 1903226685 1139520818 1485673647 0 0 0 0) := by
  unfold ProductNode2396
  rw [ProductNode2395Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 465672268 1903226685 1139520818 1485673647 0 0 0 0 465672269 1903226685 1139520818 1485673647 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2396Value
def ProductNode2397 : WideExact := ProductNode2393 ^ 0
theorem ProductNode2397Value : ProductNode2397 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2397
  rw [ProductNode2393Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2397Value
def ProductNode2398 : WideExact := ProductNode2393 ^ 1
theorem ProductNode2398Value : ProductNode2398 = (word 1371490195 0 0 0 0 0 0 0) := by
  unfold ProductNode2398
  have hp := ProductNode2397Value
  change (ProductNode2393) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2393Value] at hp
  rw [ProductNode2393Value]
  exact product_power (word 1371490195 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1371490195 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1371490195 0 0 0 0 0 0 0 1371490195 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2398Value
def ProductNode2399 : WideExact := ProductNode2393 ^ 2
theorem ProductNode2399Value : ProductNode2399 = (word 462557911 0 0 0 0 0 0 0) := by
  unfold ProductNode2399
  have hp := ProductNode2398Value
  change (ProductNode2393) ^ 1 = (word 1371490195 0 0 0 0 0 0 0) at hp
  rw [ProductNode2393Value] at hp
  rw [ProductNode2393Value]
  exact product_power (word 1371490195 0 0 0 0 0 0 0) (word 1371490195 0 0 0 0 0 0 0) (word 462557911 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1371490195 0 0 0 0 0 0 0 1371490195 0 0 0 0 0 0 0 462557911 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2399Value
end AspisRefine.PinnedArithmetic
