import AspisPinnedProductChunk29
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1
def ProductNode2250 : WideExact := (LiteralOpeningView.eK Final05Point) * ProductNode2249
theorem ProductNode2250Value : ProductNode2250 = (word 1308388820 775198068 1171385201 1234129737 0 0 0 0) := by
  unfold ProductNode2250
  rw [show (LiteralOpeningView.eK Final05Point) = (word 639854340 1505613629 721457992 715650501 0 0 0 0) from rfl]
  rw [ProductNode2249Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 1912532106 0 0 0 0 0 0 0 1308388820 775198068 1171385201 1234129737 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2250Value
def ProductNode2251 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2250
theorem ProductNode2251Value : ProductNode2251 = (word 1308388821 775198068 1171385201 1234129737 0 0 0 0) := by
  unfold ProductNode2251
  rw [ProductNode2250Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1308388820 775198068 1171385201 1234129737 0 0 0 0 1308388821 775198068 1171385201 1234129737 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2251Value
def ProductNode2252 : WideExact := ProductNode2248 ^ 0
theorem ProductNode2252Value : ProductNode2252 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2252
  rw [ProductNode2248Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2252Value
def ProductNode2253 : WideExact := ProductNode2248 ^ 1
theorem ProductNode2253Value : ProductNode2253 = (word 1912532107 0 0 0 0 0 0 0) := by
  unfold ProductNode2253
  have hp := ProductNode2252Value
  change (ProductNode2248) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2248Value] at hp
  rw [ProductNode2248Value]
  exact product_power (word 1912532107 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1912532107 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1912532107 0 0 0 0 0 0 0 1912532107 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2253Value
def ProductNode2254 : WideExact := ProductNode2248 ^ 2
theorem ProductNode2254Value : ProductNode2254 = (word 1508550867 0 0 0 0 0 0 0) := by
  unfold ProductNode2254
  have hp := ProductNode2253Value
  change (ProductNode2248) ^ 1 = (word 1912532107 0 0 0 0 0 0 0) at hp
  rw [ProductNode2248Value] at hp
  rw [ProductNode2248Value]
  exact product_power (word 1912532107 0 0 0 0 0 0 0) (word 1912532107 0 0 0 0 0 0 0) (word 1508550867 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1912532107 0 0 0 0 0 0 0 1912532107 0 0 0 0 0 0 0 1508550867 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2254Value
def ProductNode2255 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2254
theorem ProductNode2255Value : ProductNode2255 = (word 869618087 0 0 0 0 0 0 0) := by
  unfold ProductNode2255
  rw [ProductNode2254Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1508550867 0 0 0 0 0 0 0 869618087 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2255Value
def ProductNode2256 : WideExact := ProductNode2255 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2256Value : ProductNode2256 = (word 869618086 0 0 0 0 0 0 0) := by
  unfold ProductNode2256
  rw [ProductNode2255Value]
  exact product_sub (word 869618087 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 869618086 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 869618086 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 869618087 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2256Value
def ProductNode2257 : WideExact := ProductNode2251 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode2257Value : ProductNode2257 = (word 1308388821 775198068 1171385201 1234129737 0 0 0 0) := by
  unfold ProductNode2257
  rw [ProductNode2251Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode2257Value
def ProductNode2258 : WideExact := ProductNode2243 * ProductNode2257
theorem ProductNode2258Value : ProductNode2258 = (word 215720716 612914341 170491804 1213710339 0 0 0 0) := by
  unfold ProductNode2258
  rw [ProductNode2243Value,ProductNode2257Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2078594139 141567789 476095978 686898817 0 0 0 0 1308388821 775198068 1171385201 1234129737 0 0 0 0 215720716 612914341 170491804 1213710339 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2258Value
def ProductNode2259 : WideExact := ProductNode2235 * ProductNode2258
theorem ProductNode2259Value : ProductNode2259 = (word 1336590717 613571096 1999823844 247632052 0 0 0 0) := by
  unfold ProductNode2259
  rw [ProductNode2235Value,ProductNode2258Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 983778286 2070142332 411895509 1377268187 0 0 0 0 215720716 612914341 170491804 1213710339 0 0 0 0 1336590717 613571096 1999823844 247632052 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2259Value
def ProductNode2260 : WideExact := ProductNode2227 * ProductNode2259
theorem ProductNode2260Value : ProductNode2260 = (word 422101309 213428762 94911599 747714022 0 0 0 0) := by
  unfold ProductNode2260
  rw [ProductNode2227Value,ProductNode2259Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 355481865 1145091554 977161689 2098036267 0 0 0 0 1336590717 613571096 1999823844 247632052 0 0 0 0 422101309 213428762 94911599 747714022 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2260Value
def ProductNode2261 : WideExact := ProductNode2219 * ProductNode2260
theorem ProductNode2261Value : ProductNode2261 = (word 1230030280 1452285654 1027132646 1696214839 0 0 0 0) := by
  unfold ProductNode2261
  rw [ProductNode2219Value,ProductNode2260Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1431803730 101773331 1768224552 1284207919 0 0 0 0 422101309 213428762 94911599 747714022 0 0 0 0 1230030280 1452285654 1027132646 1696214839 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2261Value
def ProductNode2262 : WideExact := ProductNode2211 * ProductNode2261
theorem ProductNode2262Value : ProductNode2262 = (word 172097772 1927158085 1351029470 127337154 0 0 0 0) := by
  unfold ProductNode2262
  rw [ProductNode2211Value,ProductNode2261Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1325685047 1348675573 383521467 1967781101 0 0 0 0 1230030280 1452285654 1027132646 1696214839 0 0 0 0 172097772 1927158085 1351029470 127337154 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2262Value
def ProductNode2263 : WideExact := (word 770270429 0 0 0 0 0 0 0) ^ 0
theorem ProductNode2263Value : ProductNode2263 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2263
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2263Value
def ProductNode2264 : WideExact := (word 770270429 0 0 0 0 0 0 0) ^ 1
theorem ProductNode2264Value : ProductNode2264 = (word 770270429 0 0 0 0 0 0 0) := by
  unfold ProductNode2264
  have hp := ProductNode2263Value
  change ((word 770270429 0 0 0 0 0 0 0)) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 770270429 0 0 0 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  exact product_power (word 770270429 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 770270429 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 770270429 0 0 0 0 0 0 0 770270429 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2264Value
def ProductNode2265 : WideExact := (word 770270429 0 0 0 0 0 0 0) ^ 2
theorem ProductNode2265Value : ProductNode2265 = (word 75443014 0 0 0 0 0 0 0) := by
  unfold ProductNode2265
  have hp := ProductNode2264Value
  change ((word 770270429 0 0 0 0 0 0 0)) ^ 1 = (word 770270429 0 0 0 0 0 0 0) at hp
  change (word 770270429 0 0 0 0 0 0 0) ^ 1 = (word 770270429 0 0 0 0 0 0 0) at hp
  exact product_power (word 770270429 0 0 0 0 0 0 0) (word 770270429 0 0 0 0 0 0 0) (word 75443014 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 770270429 0 0 0 0 0 0 0 770270429 0 0 0 0 0 0 0 75443014 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2265Value
def ProductNode2266 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2265
theorem ProductNode2266Value : ProductNode2266 = (word 150886028 0 0 0 0 0 0 0) := by
  unfold ProductNode2266
  rw [ProductNode2265Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 75443014 0 0 0 0 0 0 0 150886028 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2266Value
def ProductNode2267 : WideExact := ProductNode2266 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2267Value : ProductNode2267 = (word 150886027 0 0 0 0 0 0 0) := by
  unfold ProductNode2267
  rw [ProductNode2266Value]
  exact product_sub (word 150886028 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 150886027 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 150886027 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 150886028 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2267Value
def ProductNode2268 : WideExact := ProductNode2267 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2268Value : ProductNode2268 = (word 150886026 0 0 0 0 0 0 0) := by
  unfold ProductNode2268
  rw [ProductNode2267Value]
  exact product_sub (word 150886027 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 150886026 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 150886026 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 150886027 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2268Value
def ProductNode2269 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode2268
theorem ProductNode2269Value : ProductNode2269 = (word 1994452473 1089184160 1044217877 852597711 0 0 0 0) := by
  unfold ProductNode2269
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode2268Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 150886026 0 0 0 0 0 0 0 1994452473 1089184160 1044217877 852597711 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2269Value
def ProductNode2270 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2269
theorem ProductNode2270Value : ProductNode2270 = (word 1994452474 1089184160 1044217877 852597711 0 0 0 0) := by
  unfold ProductNode2270
  rw [ProductNode2269Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1994452473 1089184160 1044217877 852597711 0 0 0 0 1994452474 1089184160 1044217877 852597711 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2270Value
def ProductNode2271 : WideExact := ProductNode2267 ^ 0
theorem ProductNode2271Value : ProductNode2271 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2271
  rw [ProductNode2267Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2271Value
def ProductNode2272 : WideExact := ProductNode2267 ^ 1
theorem ProductNode2272Value : ProductNode2272 = (word 150886027 0 0 0 0 0 0 0) := by
  unfold ProductNode2272
  have hp := ProductNode2271Value
  change (ProductNode2267) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2267Value] at hp
  rw [ProductNode2267Value]
  exact product_power (word 150886027 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 150886027 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 150886027 0 0 0 0 0 0 0 150886027 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2272Value
def ProductNode2273 : WideExact := ProductNode2267 ^ 2
theorem ProductNode2273Value : ProductNode2273 = (word 163017642 0 0 0 0 0 0 0) := by
  unfold ProductNode2273
  have hp := ProductNode2272Value
  change (ProductNode2267) ^ 1 = (word 150886027 0 0 0 0 0 0 0) at hp
  rw [ProductNode2267Value] at hp
  rw [ProductNode2267Value]
  exact product_power (word 150886027 0 0 0 0 0 0 0) (word 150886027 0 0 0 0 0 0 0) (word 163017642 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 150886027 0 0 0 0 0 0 0 150886027 0 0 0 0 0 0 0 163017642 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2273Value
def ProductNode2274 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2273
theorem ProductNode2274Value : ProductNode2274 = (word 326035284 0 0 0 0 0 0 0) := by
  unfold ProductNode2274
  rw [ProductNode2273Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 163017642 0 0 0 0 0 0 0 326035284 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2274Value
def ProductNode2275 : WideExact := ProductNode2274 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2275Value : ProductNode2275 = (word 326035283 0 0 0 0 0 0 0) := by
  unfold ProductNode2275
  rw [ProductNode2274Value]
  exact product_sub (word 326035284 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 326035283 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 326035283 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 326035284 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2275Value
def ProductNode2276 : WideExact := ProductNode2275 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2276Value : ProductNode2276 = (word 326035282 0 0 0 0 0 0 0) := by
  unfold ProductNode2276
  rw [ProductNode2275Value]
  exact product_sub (word 326035283 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 326035282 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 326035282 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 326035283 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2276Value
def ProductNode2277 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode2276
theorem ProductNode2277Value : ProductNode2277 = (word 1990854805 299165224 1850278961 1780223842 0 0 0 0) := by
  unfold ProductNode2277
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode2276Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 326035282 0 0 0 0 0 0 0 1990854805 299165224 1850278961 1780223842 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2277Value
def ProductNode2278 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2277
theorem ProductNode2278Value : ProductNode2278 = (word 1990854806 299165224 1850278961 1780223842 0 0 0 0) := by
  unfold ProductNode2278
  rw [ProductNode2277Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1990854805 299165224 1850278961 1780223842 0 0 0 0 1990854806 299165224 1850278961 1780223842 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2278Value
def ProductNode2279 : WideExact := ProductNode2275 ^ 0
theorem ProductNode2279Value : ProductNode2279 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2279
  rw [ProductNode2275Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2279Value
def ProductNode2280 : WideExact := ProductNode2275 ^ 1
theorem ProductNode2280Value : ProductNode2280 = (word 326035283 0 0 0 0 0 0 0) := by
  unfold ProductNode2280
  have hp := ProductNode2279Value
  change (ProductNode2275) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2275Value] at hp
  rw [ProductNode2275Value]
  exact product_power (word 326035283 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 326035283 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 326035283 0 0 0 0 0 0 0 326035283 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2280Value
def ProductNode2281 : WideExact := ProductNode2275 ^ 2
theorem ProductNode2281Value : ProductNode2281 = (word 1900949932 0 0 0 0 0 0 0) := by
  unfold ProductNode2281
  have hp := ProductNode2280Value
  change (ProductNode2275) ^ 1 = (word 326035283 0 0 0 0 0 0 0) at hp
  rw [ProductNode2275Value] at hp
  rw [ProductNode2275Value]
  exact product_power (word 326035283 0 0 0 0 0 0 0) (word 326035283 0 0 0 0 0 0 0) (word 1900949932 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 326035283 0 0 0 0 0 0 0 326035283 0 0 0 0 0 0 0 1900949932 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2281Value
def ProductNode2282 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2281
theorem ProductNode2282Value : ProductNode2282 = (word 1654416217 0 0 0 0 0 0 0) := by
  unfold ProductNode2282
  rw [ProductNode2281Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1900949932 0 0 0 0 0 0 0 1654416217 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2282Value
def ProductNode2283 : WideExact := ProductNode2282 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2283Value : ProductNode2283 = (word 1654416216 0 0 0 0 0 0 0) := by
  unfold ProductNode2283
  rw [ProductNode2282Value]
  exact product_sub (word 1654416217 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1654416216 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1654416216 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1654416217 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2283Value
def ProductNode2284 : WideExact := ProductNode2283 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2284Value : ProductNode2284 = (word 1654416215 0 0 0 0 0 0 0) := by
  unfold ProductNode2284
  rw [ProductNode2283Value]
  exact product_sub (word 1654416216 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1654416215 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1654416215 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1654416216 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2284Value
def ProductNode2285 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode2284
theorem ProductNode2285Value : ProductNode2285 = (word 2002713174 1458142440 217961948 1036186924 0 0 0 0) := by
  unfold ProductNode2285
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode2284Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 1654416215 0 0 0 0 0 0 0 2002713174 1458142440 217961948 1036186924 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2285Value
def ProductNode2286 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2285
theorem ProductNode2286Value : ProductNode2286 = (word 2002713175 1458142440 217961948 1036186924 0 0 0 0) := by
  unfold ProductNode2286
  rw [ProductNode2285Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2002713174 1458142440 217961948 1036186924 0 0 0 0 2002713175 1458142440 217961948 1036186924 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2286Value
def ProductNode2287 : WideExact := ProductNode2283 ^ 0
theorem ProductNode2287Value : ProductNode2287 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2287
  rw [ProductNode2283Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2287Value
def ProductNode2288 : WideExact := ProductNode2283 ^ 1
theorem ProductNode2288Value : ProductNode2288 = (word 1654416216 0 0 0 0 0 0 0) := by
  unfold ProductNode2288
  have hp := ProductNode2287Value
  change (ProductNode2283) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2283Value] at hp
  rw [ProductNode2283Value]
  exact product_power (word 1654416216 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1654416216 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1654416216 0 0 0 0 0 0 0 1654416216 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2288Value
def ProductNode2289 : WideExact := ProductNode2283 ^ 2
theorem ProductNode2289Value : ProductNode2289 = (word 1707435377 0 0 0 0 0 0 0) := by
  unfold ProductNode2289
  have hp := ProductNode2288Value
  change (ProductNode2283) ^ 1 = (word 1654416216 0 0 0 0 0 0 0) at hp
  rw [ProductNode2283Value] at hp
  rw [ProductNode2283Value]
  exact product_power (word 1654416216 0 0 0 0 0 0 0) (word 1654416216 0 0 0 0 0 0 0) (word 1707435377 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1654416216 0 0 0 0 0 0 0 1654416216 0 0 0 0 0 0 0 1707435377 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2289Value
def ProductNode2290 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2289
theorem ProductNode2290Value : ProductNode2290 = (word 1267387107 0 0 0 0 0 0 0) := by
  unfold ProductNode2290
  rw [ProductNode2289Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1707435377 0 0 0 0 0 0 0 1267387107 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2290Value
def ProductNode2291 : WideExact := ProductNode2290 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2291Value : ProductNode2291 = (word 1267387106 0 0 0 0 0 0 0) := by
  unfold ProductNode2291
  rw [ProductNode2290Value]
  exact product_sub (word 1267387107 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1267387106 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1267387106 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1267387107 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2291Value
def ProductNode2292 : WideExact := ProductNode2291 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2292Value : ProductNode2292 = (word 1267387105 0 0 0 0 0 0 0) := by
  unfold ProductNode2292
  rw [ProductNode2291Value]
  exact product_sub (word 1267387106 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1267387105 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1267387105 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1267387106 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2292Value
def ProductNode2293 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode2292
theorem ProductNode2293Value : ProductNode2293 = (word 659781056 311662812 1044797435 1992477487 0 0 0 0) := by
  unfold ProductNode2293
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode2292Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 1267387105 0 0 0 0 0 0 0 659781056 311662812 1044797435 1992477487 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2293Value
def ProductNode2294 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2293
theorem ProductNode2294Value : ProductNode2294 = (word 659781057 311662812 1044797435 1992477487 0 0 0 0) := by
  unfold ProductNode2294
  rw [ProductNode2293Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 659781056 311662812 1044797435 1992477487 0 0 0 0 659781057 311662812 1044797435 1992477487 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2294Value
def ProductNode2295 : WideExact := ProductNode2291 ^ 0
theorem ProductNode2295Value : ProductNode2295 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2295
  rw [ProductNode2291Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2295Value
def ProductNode2296 : WideExact := ProductNode2291 ^ 1
theorem ProductNode2296Value : ProductNode2296 = (word 1267387106 0 0 0 0 0 0 0) := by
  unfold ProductNode2296
  have hp := ProductNode2295Value
  change (ProductNode2291) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2291Value] at hp
  rw [ProductNode2291Value]
  exact product_power (word 1267387106 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1267387106 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1267387106 0 0 0 0 0 0 0 1267387106 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2296Value
def ProductNode2297 : WideExact := ProductNode2291 ^ 2
theorem ProductNode2297Value : ProductNode2297 = (word 1963371459 0 0 0 0 0 0 0) := by
  unfold ProductNode2297
  have hp := ProductNode2296Value
  change (ProductNode2291) ^ 1 = (word 1267387106 0 0 0 0 0 0 0) at hp
  rw [ProductNode2291Value] at hp
  rw [ProductNode2291Value]
  exact product_power (word 1267387106 0 0 0 0 0 0 0) (word 1267387106 0 0 0 0 0 0 0) (word 1963371459 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1267387106 0 0 0 0 0 0 0 1267387106 0 0 0 0 0 0 0 1963371459 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2297Value
def ProductNode2298 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2297
theorem ProductNode2298Value : ProductNode2298 = (word 1779259271 0 0 0 0 0 0 0) := by
  unfold ProductNode2298
  rw [ProductNode2297Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1963371459 0 0 0 0 0 0 0 1779259271 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2298Value
def ProductNode2299 : WideExact := ProductNode2298 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2299Value : ProductNode2299 = (word 1779259270 0 0 0 0 0 0 0) := by
  unfold ProductNode2299
  rw [ProductNode2298Value]
  exact product_sub (word 1779259271 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1779259270 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1779259270 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1779259271 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2299Value
def ProductNode2300 : WideExact := ProductNode2299 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2300Value : ProductNode2300 = (word 1779259269 0 0 0 0 0 0 0) := by
  unfold ProductNode2300
  rw [ProductNode2299Value]
  exact product_sub (word 1779259270 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1779259269 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1779259269 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1779259270 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2300Value
def ProductNode2301 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode2300
theorem ProductNode2301Value : ProductNode2301 = (word 20911772 959732426 1316481271 818065859 0 0 0 0) := by
  unfold ProductNode2301
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode2300Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 1779259269 0 0 0 0 0 0 0 20911772 959732426 1316481271 818065859 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2301Value
def ProductNode2302 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2301
theorem ProductNode2302Value : ProductNode2302 = (word 20911773 959732426 1316481271 818065859 0 0 0 0) := by
  unfold ProductNode2302
  rw [ProductNode2301Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 20911772 959732426 1316481271 818065859 0 0 0 0 20911773 959732426 1316481271 818065859 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2302Value
def ProductNode2303 : WideExact := ProductNode2299 ^ 0
theorem ProductNode2303Value : ProductNode2303 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2303
  rw [ProductNode2299Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2303Value
def ProductNode2304 : WideExact := ProductNode2299 ^ 1
theorem ProductNode2304Value : ProductNode2304 = (word 1779259270 0 0 0 0 0 0 0) := by
  unfold ProductNode2304
  have hp := ProductNode2303Value
  change (ProductNode2299) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2299Value] at hp
  rw [ProductNode2299Value]
  exact product_power (word 1779259270 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1779259270 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1779259270 0 0 0 0 0 0 0 1779259270 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2304Value
def ProductNode2305 : WideExact := ProductNode2299 ^ 2
theorem ProductNode2305Value : ProductNode2305 = (word 1365668990 0 0 0 0 0 0 0) := by
  unfold ProductNode2305
  have hp := ProductNode2304Value
  change (ProductNode2299) ^ 1 = (word 1779259270 0 0 0 0 0 0 0) at hp
  rw [ProductNode2299Value] at hp
  rw [ProductNode2299Value]
  exact product_power (word 1779259270 0 0 0 0 0 0 0) (word 1779259270 0 0 0 0 0 0 0) (word 1365668990 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1779259270 0 0 0 0 0 0 0 1779259270 0 0 0 0 0 0 0 1365668990 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2305Value
def ProductNode2306 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2305
theorem ProductNode2306Value : ProductNode2306 = (word 583854333 0 0 0 0 0 0 0) := by
  unfold ProductNode2306
  rw [ProductNode2305Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1365668990 0 0 0 0 0 0 0 583854333 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2306Value
def ProductNode2307 : WideExact := ProductNode2306 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2307Value : ProductNode2307 = (word 583854332 0 0 0 0 0 0 0) := by
  unfold ProductNode2307
  rw [ProductNode2306Value]
  exact product_sub (word 583854333 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 583854332 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 583854332 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 583854333 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2307Value
def ProductNode2308 : WideExact := ProductNode2307 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2308Value : ProductNode2308 = (word 583854331 0 0 0 0 0 0 0) := by
  unfold ProductNode2308
  rw [ProductNode2307Value]
  exact product_sub (word 583854332 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 583854331 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 583854331 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 583854332 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2308Value
def ProductNode2309 : WideExact := (LiteralOpeningView.eK Final05Point) * ProductNode2308
theorem ProductNode2309Value : ProductNode2309 = (word 597693984 1060333538 672835047 402482883 0 0 0 0) := by
  unfold ProductNode2309
  rw [show (LiteralOpeningView.eK Final05Point) = (word 639854340 1505613629 721457992 715650501 0 0 0 0) from rfl]
  rw [ProductNode2308Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 583854331 0 0 0 0 0 0 0 597693984 1060333538 672835047 402482883 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2309Value
def ProductNode2310 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2309
theorem ProductNode2310Value : ProductNode2310 = (word 597693985 1060333538 672835047 402482883 0 0 0 0) := by
  unfold ProductNode2310
  rw [ProductNode2309Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 597693984 1060333538 672835047 402482883 0 0 0 0 597693985 1060333538 672835047 402482883 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2310Value
def ProductNode2311 : WideExact := ProductNode2307 ^ 0
theorem ProductNode2311Value : ProductNode2311 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2311
  rw [ProductNode2307Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2311Value
def ProductNode2312 : WideExact := ProductNode2307 ^ 1
theorem ProductNode2312Value : ProductNode2312 = (word 583854332 0 0 0 0 0 0 0) := by
  unfold ProductNode2312
  have hp := ProductNode2311Value
  change (ProductNode2307) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2307Value] at hp
  rw [ProductNode2307Value]
  exact product_power (word 583854332 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 583854332 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 583854332 0 0 0 0 0 0 0 583854332 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2312Value
def ProductNode2313 : WideExact := ProductNode2307 ^ 2
theorem ProductNode2313Value : ProductNode2313 = (word 522181598 0 0 0 0 0 0 0) := by
  unfold ProductNode2313
  have hp := ProductNode2312Value
  change (ProductNode2307) ^ 1 = (word 583854332 0 0 0 0 0 0 0) at hp
  rw [ProductNode2307Value] at hp
  rw [ProductNode2307Value]
  exact product_power (word 583854332 0 0 0 0 0 0 0) (word 583854332 0 0 0 0 0 0 0) (word 522181598 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 583854332 0 0 0 0 0 0 0 583854332 0 0 0 0 0 0 0 522181598 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2313Value
def ProductNode2314 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2313
theorem ProductNode2314Value : ProductNode2314 = (word 1044363196 0 0 0 0 0 0 0) := by
  unfold ProductNode2314
  rw [ProductNode2313Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 522181598 0 0 0 0 0 0 0 1044363196 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2314Value
def ProductNode2315 : WideExact := ProductNode2314 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2315Value : ProductNode2315 = (word 1044363195 0 0 0 0 0 0 0) := by
  unfold ProductNode2315
  rw [ProductNode2314Value]
  exact product_sub (word 1044363196 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1044363195 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1044363195 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1044363196 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2315Value
def ProductNode2316 : WideExact := ProductNode2310 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode2316Value : ProductNode2316 = (word 597693985 1060333538 672835047 402482883 0 0 0 0) := by
  unfold ProductNode2316
  rw [ProductNode2310Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode2316Value
def ProductNode2317 : WideExact := ProductNode2302 * ProductNode2316
theorem ProductNode2317Value : ProductNode2317 = (word 404123012 487645927 1154263496 1946447998 0 0 0 0) := by
  unfold ProductNode2317
  rw [ProductNode2302Value,ProductNode2316Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 20911773 959732426 1316481271 818065859 0 0 0 0 597693985 1060333538 672835047 402482883 0 0 0 0 404123012 487645927 1154263496 1946447998 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2317Value
def ProductNode2318 : WideExact := ProductNode2294 * ProductNode2317
theorem ProductNode2318Value : ProductNode2318 = (word 398232537 476357590 369913789 1930847964 0 0 0 0) := by
  unfold ProductNode2318
  rw [ProductNode2294Value,ProductNode2317Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 659781057 311662812 1044797435 1992477487 0 0 0 0 404123012 487645927 1154263496 1946447998 0 0 0 0 398232537 476357590 369913789 1930847964 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2318Value
def ProductNode2319 : WideExact := ProductNode2286 * ProductNode2318
theorem ProductNode2319Value : ProductNode2319 = (word 54551508 157340349 1679295218 199276606 0 0 0 0) := by
  unfold ProductNode2319
  rw [ProductNode2286Value,ProductNode2318Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2002713175 1458142440 217961948 1036186924 0 0 0 0 398232537 476357590 369913789 1930847964 0 0 0 0 54551508 157340349 1679295218 199276606 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2319Value
def ProductNode2320 : WideExact := ProductNode2278 * ProductNode2319
theorem ProductNode2320Value : ProductNode2320 = (word 312526332 2129976901 1766583150 428533885 0 0 0 0) := by
  unfold ProductNode2320
  rw [ProductNode2278Value,ProductNode2319Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1990854806 299165224 1850278961 1780223842 0 0 0 0 54551508 157340349 1679295218 199276606 0 0 0 0 312526332 2129976901 1766583150 428533885 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2320Value
def ProductNode2321 : WideExact := ProductNode2270 * ProductNode2320
theorem ProductNode2321Value : ProductNode2321 = (word 1783482475 1909454126 1130455881 491201313 0 0 0 0) := by
  unfold ProductNode2321
  rw [ProductNode2270Value,ProductNode2320Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1994452474 1089184160 1044217877 852597711 0 0 0 0 312526332 2129976901 1766583150 428533885 0 0 0 0 1783482475 1909454126 1130455881 491201313 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2321Value
def ProductNode2322 : WideExact := (word 234342612 0 0 0 0 0 0 0) ^ 0
theorem ProductNode2322Value : ProductNode2322 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2322
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2322Value
def ProductNode2323 : WideExact := (word 234342612 0 0 0 0 0 0 0) ^ 1
theorem ProductNode2323Value : ProductNode2323 = (word 234342612 0 0 0 0 0 0 0) := by
  unfold ProductNode2323
  have hp := ProductNode2322Value
  change ((word 234342612 0 0 0 0 0 0 0)) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 234342612 0 0 0 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  exact product_power (word 234342612 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 234342612 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 234342612 0 0 0 0 0 0 0 234342612 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2323Value
def ProductNode2324 : WideExact := (word 234342612 0 0 0 0 0 0 0) ^ 2
theorem ProductNode2324Value : ProductNode2324 = (word 808068101 0 0 0 0 0 0 0) := by
  unfold ProductNode2324
  have hp := ProductNode2323Value
  change ((word 234342612 0 0 0 0 0 0 0)) ^ 1 = (word 234342612 0 0 0 0 0 0 0) at hp
  change (word 234342612 0 0 0 0 0 0 0) ^ 1 = (word 234342612 0 0 0 0 0 0 0) at hp
  exact product_power (word 234342612 0 0 0 0 0 0 0) (word 234342612 0 0 0 0 0 0 0) (word 808068101 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 234342612 0 0 0 0 0 0 0 234342612 0 0 0 0 0 0 0 808068101 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2324Value
end AspisRefine.PinnedArithmetic
