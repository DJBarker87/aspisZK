import AspisPinnedProductChunk29
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1
attribute [local irreducible] word
def ProductNode2250 : WideExact := ProductNode2244 ^ 2
theorem ProductNode2250Value : ProductNode2250 = (word 1695994173 0 0 0 0 0 0 0) := by
  unfold ProductNode2250
  have hp := ProductNode2249Value
  change (ProductNode2244) ^ 1 = (word 254816023 0 0 0 0 0 0 0) at hp
  rw [ProductNode2244Value] at hp
  rw [ProductNode2244Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 254816023 0 0 0 0 0 0 0 254816023 0 0 0 0 0 0 0 1695994173 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2250Value
def ProductNode2251 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2250
theorem ProductNode2251Value : ProductNode2251 = (word 1244504699 0 0 0 0 0 0 0) := by
  unfold ProductNode2251
  rw [ProductNode2250Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1695994173 0 0 0 0 0 0 0 1244504699 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2251Value
def ProductNode2252 : WideExact := ProductNode2251 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2252Value : ProductNode2252 = (word 1244504698 0 0 0 0 0 0 0) := by
  unfold ProductNode2252
  rw [ProductNode2251Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1244504698 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1244504699 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2252Value
def ProductNode2253 : WideExact := ProductNode2252 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2253Value : ProductNode2253 = (word 1244504697 0 0 0 0 0 0 0) := by
  unfold ProductNode2253
  rw [ProductNode2252Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1244504697 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1244504698 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2253Value
def ProductNode2254 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode2253
theorem ProductNode2254Value : ProductNode2254 = (word 2078594138 141567789 476095978 686898817 0 0 0 0) := by
  unfold ProductNode2254
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode2253Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 1244504697 0 0 0 0 0 0 0 2078594138 141567789 476095978 686898817 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2254Value
def ProductNode2255 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2254
theorem ProductNode2255Value : ProductNode2255 = (word 2078594139 141567789 476095978 686898817 0 0 0 0) := by
  unfold ProductNode2255
  rw [ProductNode2254Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2078594138 141567789 476095978 686898817 0 0 0 0 2078594139 141567789 476095978 686898817 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2255Value
def ProductNode2256 : WideExact := ProductNode2252 ^ 0
theorem ProductNode2256Value : ProductNode2256 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2256
  rw [ProductNode2252Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2256Value
def ProductNode2257 : WideExact := ProductNode2252 ^ 1
theorem ProductNode2257Value : ProductNode2257 = (word 1244504698 0 0 0 0 0 0 0) := by
  unfold ProductNode2257
  have hp := ProductNode2256Value
  change (ProductNode2252) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2252Value] at hp
  rw [ProductNode2252Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1244504698 0 0 0 0 0 0 0 1244504698 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2257Value
def ProductNode2258 : WideExact := ProductNode2252 ^ 2
theorem ProductNode2258Value : ProductNode2258 = (word 956266054 0 0 0 0 0 0 0) := by
  unfold ProductNode2258
  have hp := ProductNode2257Value
  change (ProductNode2252) ^ 1 = (word 1244504698 0 0 0 0 0 0 0) at hp
  rw [ProductNode2252Value] at hp
  rw [ProductNode2252Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1244504698 0 0 0 0 0 0 0 1244504698 0 0 0 0 0 0 0 956266054 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2258Value
def ProductNode2259 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2258
theorem ProductNode2259Value : ProductNode2259 = (word 1912532108 0 0 0 0 0 0 0) := by
  unfold ProductNode2259
  rw [ProductNode2258Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 956266054 0 0 0 0 0 0 0 1912532108 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2259Value
def ProductNode2260 : WideExact := ProductNode2259 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2260Value : ProductNode2260 = (word 1912532107 0 0 0 0 0 0 0) := by
  unfold ProductNode2260
  rw [ProductNode2259Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1912532107 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1912532108 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2260Value
def ProductNode2261 : WideExact := ProductNode2260 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2261Value : ProductNode2261 = (word 1912532106 0 0 0 0 0 0 0) := by
  unfold ProductNode2261
  rw [ProductNode2260Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1912532106 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1912532107 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2261Value
def ProductNode2262 : WideExact := (LiteralOpeningView.eK Final05Point) * ProductNode2261
theorem ProductNode2262Value : ProductNode2262 = (word 1308388820 775198068 1171385201 1234129737 0 0 0 0) := by
  unfold ProductNode2262
  rw [show (LiteralOpeningView.eK Final05Point) = (word 639854340 1505613629 721457992 715650501 0 0 0 0) from rfl]
  rw [ProductNode2261Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 1912532106 0 0 0 0 0 0 0 1308388820 775198068 1171385201 1234129737 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2262Value
def ProductNode2263 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2262
theorem ProductNode2263Value : ProductNode2263 = (word 1308388821 775198068 1171385201 1234129737 0 0 0 0) := by
  unfold ProductNode2263
  rw [ProductNode2262Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1308388820 775198068 1171385201 1234129737 0 0 0 0 1308388821 775198068 1171385201 1234129737 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2263Value
def ProductNode2264 : WideExact := ProductNode2260 ^ 0
theorem ProductNode2264Value : ProductNode2264 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2264
  rw [ProductNode2260Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2264Value
def ProductNode2265 : WideExact := ProductNode2260 ^ 1
theorem ProductNode2265Value : ProductNode2265 = (word 1912532107 0 0 0 0 0 0 0) := by
  unfold ProductNode2265
  have hp := ProductNode2264Value
  change (ProductNode2260) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2260Value] at hp
  rw [ProductNode2260Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1912532107 0 0 0 0 0 0 0 1912532107 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2265Value
def ProductNode2266 : WideExact := ProductNode2260 ^ 2
theorem ProductNode2266Value : ProductNode2266 = (word 1508550867 0 0 0 0 0 0 0) := by
  unfold ProductNode2266
  have hp := ProductNode2265Value
  change (ProductNode2260) ^ 1 = (word 1912532107 0 0 0 0 0 0 0) at hp
  rw [ProductNode2260Value] at hp
  rw [ProductNode2260Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1912532107 0 0 0 0 0 0 0 1912532107 0 0 0 0 0 0 0 1508550867 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2266Value
def ProductNode2267 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2266
theorem ProductNode2267Value : ProductNode2267 = (word 869618087 0 0 0 0 0 0 0) := by
  unfold ProductNode2267
  rw [ProductNode2266Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1508550867 0 0 0 0 0 0 0 869618087 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2267Value
def ProductNode2268 : WideExact := ProductNode2267 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2268Value : ProductNode2268 = (word 869618086 0 0 0 0 0 0 0) := by
  unfold ProductNode2268
  rw [ProductNode2267Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 869618086 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 869618087 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2268Value
def ProductNode2269 : WideExact := ProductNode2263 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode2269Value : ProductNode2269 = (word 1308388821 775198068 1171385201 1234129737 0 0 0 0) := by
  unfold ProductNode2269
  rw [ProductNode2263Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode2269Value
def ProductNode2270 : WideExact := ProductNode2255 * ProductNode2269
theorem ProductNode2270Value : ProductNode2270 = (word 215720716 612914341 170491804 1213710339 0 0 0 0) := by
  unfold ProductNode2270
  rw [ProductNode2255Value,ProductNode2269Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2078594139 141567789 476095978 686898817 0 0 0 0 1308388821 775198068 1171385201 1234129737 0 0 0 0 215720716 612914341 170491804 1213710339 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2270Value
def ProductNode2271 : WideExact := ProductNode2247 * ProductNode2270
theorem ProductNode2271Value : ProductNode2271 = (word 1336590717 613571096 1999823844 247632052 0 0 0 0) := by
  unfold ProductNode2271
  rw [ProductNode2247Value,ProductNode2270Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 983778286 2070142332 411895509 1377268187 0 0 0 0 215720716 612914341 170491804 1213710339 0 0 0 0 1336590717 613571096 1999823844 247632052 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2271Value
def ProductNode2272 : WideExact := ProductNode2239 * ProductNode2271
theorem ProductNode2272Value : ProductNode2272 = (word 422101309 213428762 94911599 747714022 0 0 0 0) := by
  unfold ProductNode2272
  rw [ProductNode2239Value,ProductNode2271Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 355481865 1145091554 977161689 2098036267 0 0 0 0 1336590717 613571096 1999823844 247632052 0 0 0 0 422101309 213428762 94911599 747714022 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2272Value
def ProductNode2273 : WideExact := ProductNode2231 * ProductNode2272
theorem ProductNode2273Value : ProductNode2273 = (word 1230030280 1452285654 1027132646 1696214839 0 0 0 0) := by
  unfold ProductNode2273
  rw [ProductNode2231Value,ProductNode2272Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1431803730 101773331 1768224552 1284207919 0 0 0 0 422101309 213428762 94911599 747714022 0 0 0 0 1230030280 1452285654 1027132646 1696214839 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2273Value
def ProductNode2274 : WideExact := ProductNode2223 * ProductNode2273
theorem ProductNode2274Value : ProductNode2274 = (word 172097772 1927158085 1351029470 127337154 0 0 0 0) := by
  unfold ProductNode2274
  rw [ProductNode2223Value,ProductNode2273Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1325685047 1348675573 383521467 1967781101 0 0 0 0 1230030280 1452285654 1027132646 1696214839 0 0 0 0 172097772 1927158085 1351029470 127337154 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2274Value
def ProductNode2275 : WideExact := (word 770270429 0 0 0 0 0 0 0) ^ 0
theorem ProductNode2275Value : ProductNode2275 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2275
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2275Value
def ProductNode2276 : WideExact := (word 770270429 0 0 0 0 0 0 0) ^ 1
theorem ProductNode2276Value : ProductNode2276 = (word 770270429 0 0 0 0 0 0 0) := by
  unfold ProductNode2276
  have hp := ProductNode2275Value
  change ((word 770270429 0 0 0 0 0 0 0)) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 770270429 0 0 0 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 770270429 0 0 0 0 0 0 0 770270429 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2276Value
def ProductNode2277 : WideExact := (word 770270429 0 0 0 0 0 0 0) ^ 2
theorem ProductNode2277Value : ProductNode2277 = (word 75443014 0 0 0 0 0 0 0) := by
  unfold ProductNode2277
  have hp := ProductNode2276Value
  change ((word 770270429 0 0 0 0 0 0 0)) ^ 1 = (word 770270429 0 0 0 0 0 0 0) at hp
  change (word 770270429 0 0 0 0 0 0 0) ^ 1 = (word 770270429 0 0 0 0 0 0 0) at hp
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 770270429 0 0 0 0 0 0 0 770270429 0 0 0 0 0 0 0 75443014 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2277Value
def ProductNode2278 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2277
theorem ProductNode2278Value : ProductNode2278 = (word 150886028 0 0 0 0 0 0 0) := by
  unfold ProductNode2278
  rw [ProductNode2277Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 75443014 0 0 0 0 0 0 0 150886028 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2278Value
def ProductNode2279 : WideExact := ProductNode2278 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2279Value : ProductNode2279 = (word 150886027 0 0 0 0 0 0 0) := by
  unfold ProductNode2279
  rw [ProductNode2278Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 150886027 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 150886028 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2279Value
def ProductNode2280 : WideExact := ProductNode2279 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2280Value : ProductNode2280 = (word 150886026 0 0 0 0 0 0 0) := by
  unfold ProductNode2280
  rw [ProductNode2279Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 150886026 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 150886027 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2280Value
def ProductNode2281 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode2280
theorem ProductNode2281Value : ProductNode2281 = (word 1994452473 1089184160 1044217877 852597711 0 0 0 0) := by
  unfold ProductNode2281
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode2280Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 150886026 0 0 0 0 0 0 0 1994452473 1089184160 1044217877 852597711 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2281Value
def ProductNode2282 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2281
theorem ProductNode2282Value : ProductNode2282 = (word 1994452474 1089184160 1044217877 852597711 0 0 0 0) := by
  unfold ProductNode2282
  rw [ProductNode2281Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1994452473 1089184160 1044217877 852597711 0 0 0 0 1994452474 1089184160 1044217877 852597711 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2282Value
def ProductNode2283 : WideExact := ProductNode2279 ^ 0
theorem ProductNode2283Value : ProductNode2283 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2283
  rw [ProductNode2279Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2283Value
def ProductNode2284 : WideExact := ProductNode2279 ^ 1
theorem ProductNode2284Value : ProductNode2284 = (word 150886027 0 0 0 0 0 0 0) := by
  unfold ProductNode2284
  have hp := ProductNode2283Value
  change (ProductNode2279) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2279Value] at hp
  rw [ProductNode2279Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 150886027 0 0 0 0 0 0 0 150886027 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2284Value
def ProductNode2285 : WideExact := ProductNode2279 ^ 2
theorem ProductNode2285Value : ProductNode2285 = (word 163017642 0 0 0 0 0 0 0) := by
  unfold ProductNode2285
  have hp := ProductNode2284Value
  change (ProductNode2279) ^ 1 = (word 150886027 0 0 0 0 0 0 0) at hp
  rw [ProductNode2279Value] at hp
  rw [ProductNode2279Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 150886027 0 0 0 0 0 0 0 150886027 0 0 0 0 0 0 0 163017642 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2285Value
def ProductNode2286 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2285
theorem ProductNode2286Value : ProductNode2286 = (word 326035284 0 0 0 0 0 0 0) := by
  unfold ProductNode2286
  rw [ProductNode2285Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 163017642 0 0 0 0 0 0 0 326035284 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2286Value
def ProductNode2287 : WideExact := ProductNode2286 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2287Value : ProductNode2287 = (word 326035283 0 0 0 0 0 0 0) := by
  unfold ProductNode2287
  rw [ProductNode2286Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 326035283 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 326035284 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2287Value
def ProductNode2288 : WideExact := ProductNode2287 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2288Value : ProductNode2288 = (word 326035282 0 0 0 0 0 0 0) := by
  unfold ProductNode2288
  rw [ProductNode2287Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 326035282 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 326035283 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2288Value
def ProductNode2289 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode2288
theorem ProductNode2289Value : ProductNode2289 = (word 1990854805 299165224 1850278961 1780223842 0 0 0 0) := by
  unfold ProductNode2289
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode2288Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 326035282 0 0 0 0 0 0 0 1990854805 299165224 1850278961 1780223842 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2289Value
def ProductNode2290 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2289
theorem ProductNode2290Value : ProductNode2290 = (word 1990854806 299165224 1850278961 1780223842 0 0 0 0) := by
  unfold ProductNode2290
  rw [ProductNode2289Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1990854805 299165224 1850278961 1780223842 0 0 0 0 1990854806 299165224 1850278961 1780223842 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2290Value
def ProductNode2291 : WideExact := ProductNode2287 ^ 0
theorem ProductNode2291Value : ProductNode2291 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2291
  rw [ProductNode2287Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2291Value
def ProductNode2292 : WideExact := ProductNode2287 ^ 1
theorem ProductNode2292Value : ProductNode2292 = (word 326035283 0 0 0 0 0 0 0) := by
  unfold ProductNode2292
  have hp := ProductNode2291Value
  change (ProductNode2287) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2287Value] at hp
  rw [ProductNode2287Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 326035283 0 0 0 0 0 0 0 326035283 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2292Value
def ProductNode2293 : WideExact := ProductNode2287 ^ 2
theorem ProductNode2293Value : ProductNode2293 = (word 1900949932 0 0 0 0 0 0 0) := by
  unfold ProductNode2293
  have hp := ProductNode2292Value
  change (ProductNode2287) ^ 1 = (word 326035283 0 0 0 0 0 0 0) at hp
  rw [ProductNode2287Value] at hp
  rw [ProductNode2287Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 326035283 0 0 0 0 0 0 0 326035283 0 0 0 0 0 0 0 1900949932 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2293Value
def ProductNode2294 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2293
theorem ProductNode2294Value : ProductNode2294 = (word 1654416217 0 0 0 0 0 0 0) := by
  unfold ProductNode2294
  rw [ProductNode2293Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1900949932 0 0 0 0 0 0 0 1654416217 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2294Value
def ProductNode2295 : WideExact := ProductNode2294 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2295Value : ProductNode2295 = (word 1654416216 0 0 0 0 0 0 0) := by
  unfold ProductNode2295
  rw [ProductNode2294Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1654416216 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1654416217 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2295Value
def ProductNode2296 : WideExact := ProductNode2295 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2296Value : ProductNode2296 = (word 1654416215 0 0 0 0 0 0 0) := by
  unfold ProductNode2296
  rw [ProductNode2295Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1654416215 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1654416216 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2296Value
def ProductNode2297 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode2296
theorem ProductNode2297Value : ProductNode2297 = (word 2002713174 1458142440 217961948 1036186924 0 0 0 0) := by
  unfold ProductNode2297
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode2296Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 1654416215 0 0 0 0 0 0 0 2002713174 1458142440 217961948 1036186924 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2297Value
def ProductNode2298 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2297
theorem ProductNode2298Value : ProductNode2298 = (word 2002713175 1458142440 217961948 1036186924 0 0 0 0) := by
  unfold ProductNode2298
  rw [ProductNode2297Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2002713174 1458142440 217961948 1036186924 0 0 0 0 2002713175 1458142440 217961948 1036186924 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2298Value
def ProductNode2299 : WideExact := ProductNode2295 ^ 0
theorem ProductNode2299Value : ProductNode2299 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2299
  rw [ProductNode2295Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2299Value
def ProductNode2300 : WideExact := ProductNode2295 ^ 1
theorem ProductNode2300Value : ProductNode2300 = (word 1654416216 0 0 0 0 0 0 0) := by
  unfold ProductNode2300
  have hp := ProductNode2299Value
  change (ProductNode2295) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2295Value] at hp
  rw [ProductNode2295Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1654416216 0 0 0 0 0 0 0 1654416216 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2300Value
def ProductNode2301 : WideExact := ProductNode2295 ^ 2
theorem ProductNode2301Value : ProductNode2301 = (word 1707435377 0 0 0 0 0 0 0) := by
  unfold ProductNode2301
  have hp := ProductNode2300Value
  change (ProductNode2295) ^ 1 = (word 1654416216 0 0 0 0 0 0 0) at hp
  rw [ProductNode2295Value] at hp
  rw [ProductNode2295Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1654416216 0 0 0 0 0 0 0 1654416216 0 0 0 0 0 0 0 1707435377 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2301Value
def ProductNode2302 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2301
theorem ProductNode2302Value : ProductNode2302 = (word 1267387107 0 0 0 0 0 0 0) := by
  unfold ProductNode2302
  rw [ProductNode2301Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1707435377 0 0 0 0 0 0 0 1267387107 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2302Value
def ProductNode2303 : WideExact := ProductNode2302 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2303Value : ProductNode2303 = (word 1267387106 0 0 0 0 0 0 0) := by
  unfold ProductNode2303
  rw [ProductNode2302Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1267387106 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1267387107 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2303Value
def ProductNode2304 : WideExact := ProductNode2303 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2304Value : ProductNode2304 = (word 1267387105 0 0 0 0 0 0 0) := by
  unfold ProductNode2304
  rw [ProductNode2303Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1267387105 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1267387106 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2304Value
def ProductNode2305 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode2304
theorem ProductNode2305Value : ProductNode2305 = (word 659781056 311662812 1044797435 1992477487 0 0 0 0) := by
  unfold ProductNode2305
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode2304Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 1267387105 0 0 0 0 0 0 0 659781056 311662812 1044797435 1992477487 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2305Value
def ProductNode2306 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2305
theorem ProductNode2306Value : ProductNode2306 = (word 659781057 311662812 1044797435 1992477487 0 0 0 0) := by
  unfold ProductNode2306
  rw [ProductNode2305Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 659781056 311662812 1044797435 1992477487 0 0 0 0 659781057 311662812 1044797435 1992477487 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2306Value
def ProductNode2307 : WideExact := ProductNode2303 ^ 0
theorem ProductNode2307Value : ProductNode2307 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2307
  rw [ProductNode2303Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2307Value
def ProductNode2308 : WideExact := ProductNode2303 ^ 1
theorem ProductNode2308Value : ProductNode2308 = (word 1267387106 0 0 0 0 0 0 0) := by
  unfold ProductNode2308
  have hp := ProductNode2307Value
  change (ProductNode2303) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2303Value] at hp
  rw [ProductNode2303Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1267387106 0 0 0 0 0 0 0 1267387106 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2308Value
def ProductNode2309 : WideExact := ProductNode2303 ^ 2
theorem ProductNode2309Value : ProductNode2309 = (word 1963371459 0 0 0 0 0 0 0) := by
  unfold ProductNode2309
  have hp := ProductNode2308Value
  change (ProductNode2303) ^ 1 = (word 1267387106 0 0 0 0 0 0 0) at hp
  rw [ProductNode2303Value] at hp
  rw [ProductNode2303Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1267387106 0 0 0 0 0 0 0 1267387106 0 0 0 0 0 0 0 1963371459 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2309Value
def ProductNode2310 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2309
theorem ProductNode2310Value : ProductNode2310 = (word 1779259271 0 0 0 0 0 0 0) := by
  unfold ProductNode2310
  rw [ProductNode2309Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1963371459 0 0 0 0 0 0 0 1779259271 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2310Value
def ProductNode2311 : WideExact := ProductNode2310 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2311Value : ProductNode2311 = (word 1779259270 0 0 0 0 0 0 0) := by
  unfold ProductNode2311
  rw [ProductNode2310Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1779259270 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1779259271 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2311Value
def ProductNode2312 : WideExact := ProductNode2311 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2312Value : ProductNode2312 = (word 1779259269 0 0 0 0 0 0 0) := by
  unfold ProductNode2312
  rw [ProductNode2311Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1779259269 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1779259270 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2312Value
def ProductNode2313 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode2312
theorem ProductNode2313Value : ProductNode2313 = (word 20911772 959732426 1316481271 818065859 0 0 0 0) := by
  unfold ProductNode2313
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode2312Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 1779259269 0 0 0 0 0 0 0 20911772 959732426 1316481271 818065859 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2313Value
def ProductNode2314 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2313
theorem ProductNode2314Value : ProductNode2314 = (word 20911773 959732426 1316481271 818065859 0 0 0 0) := by
  unfold ProductNode2314
  rw [ProductNode2313Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 20911772 959732426 1316481271 818065859 0 0 0 0 20911773 959732426 1316481271 818065859 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2314Value
def ProductNode2315 : WideExact := ProductNode2311 ^ 0
theorem ProductNode2315Value : ProductNode2315 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2315
  rw [ProductNode2311Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2315Value
def ProductNode2316 : WideExact := ProductNode2311 ^ 1
theorem ProductNode2316Value : ProductNode2316 = (word 1779259270 0 0 0 0 0 0 0) := by
  unfold ProductNode2316
  have hp := ProductNode2315Value
  change (ProductNode2311) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2311Value] at hp
  rw [ProductNode2311Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1779259270 0 0 0 0 0 0 0 1779259270 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2316Value
def ProductNode2317 : WideExact := ProductNode2311 ^ 2
theorem ProductNode2317Value : ProductNode2317 = (word 1365668990 0 0 0 0 0 0 0) := by
  unfold ProductNode2317
  have hp := ProductNode2316Value
  change (ProductNode2311) ^ 1 = (word 1779259270 0 0 0 0 0 0 0) at hp
  rw [ProductNode2311Value] at hp
  rw [ProductNode2311Value]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1779259270 0 0 0 0 0 0 0 1779259270 0 0 0 0 0 0 0 1365668990 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2317Value
def ProductNode2318 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2317
theorem ProductNode2318Value : ProductNode2318 = (word 583854333 0 0 0 0 0 0 0) := by
  unfold ProductNode2318
  rw [ProductNode2317Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1365668990 0 0 0 0 0 0 0 583854333 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2318Value
def ProductNode2319 : WideExact := ProductNode2318 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2319Value : ProductNode2319 = (word 583854332 0 0 0 0 0 0 0) := by
  unfold ProductNode2319
  rw [ProductNode2318Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 583854332 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 583854333 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2319Value
def ProductNode2320 : WideExact := ProductNode2319 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2320Value : ProductNode2320 = (word 583854331 0 0 0 0 0 0 0) := by
  unfold ProductNode2320
  rw [ProductNode2319Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 583854331 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 583854332 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode2320Value
def ProductNode2321 : WideExact := (LiteralOpeningView.eK Final05Point) * ProductNode2320
theorem ProductNode2321Value : ProductNode2321 = (word 597693984 1060333538 672835047 402482883 0 0 0 0) := by
  unfold ProductNode2321
  rw [show (LiteralOpeningView.eK Final05Point) = (word 639854340 1505613629 721457992 715650501 0 0 0 0) from rfl]
  rw [ProductNode2320Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 583854331 0 0 0 0 0 0 0 597693984 1060333538 672835047 402482883 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2321Value
def ProductNode2322 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2321
theorem ProductNode2322Value : ProductNode2322 = (word 597693985 1060333538 672835047 402482883 0 0 0 0) := by
  unfold ProductNode2322
  rw [ProductNode2321Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 597693984 1060333538 672835047 402482883 0 0 0 0 597693985 1060333538 672835047 402482883 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode2322Value
def ProductNode2323 : WideExact := ProductNode2319 ^ 0
theorem ProductNode2323Value : ProductNode2323 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2323
  rw [ProductNode2319Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2323Value
def ProductNode2324 : WideExact := ProductNode2319 ^ 1
theorem ProductNode2324Value : ProductNode2324 = (word 583854332 0 0 0 0 0 0 0) := by
  unfold ProductNode2324
  have hp := ProductNode2323Value
  change (ProductNode2319) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2319Value] at hp
  rw [ProductNode2319Value]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 583854332 0 0 0 0 0 0 0 583854332 0 0 0 0 0 0 0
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
