import AspisPinnedProductChunk25
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1
def ProductNode1950 : WideExact := ProductNode1945 ^ 1
theorem ProductNode1950Value : ProductNode1950 = (word 484786259 0 0 0 0 0 0 0) := by
  unfold ProductNode1950
  have hp := ProductNode1949Value
  change (ProductNode1945) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1945Value] at hp
  rw [ProductNode1945Value]
  exact product_power (word 484786259 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 484786259 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 484786259 0 0 0 0 0 0 0 484786259 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1950Value
def ProductNode1951 : WideExact := ProductNode1945 ^ 2
theorem ProductNode1951Value : ProductNode1951 = (word 1395491237 0 0 0 0 0 0 0) := by
  unfold ProductNode1951
  have hp := ProductNode1950Value
  change (ProductNode1945) ^ 1 = (word 484786259 0 0 0 0 0 0 0) at hp
  rw [ProductNode1945Value] at hp
  rw [ProductNode1945Value]
  exact product_power (word 484786259 0 0 0 0 0 0 0) (word 484786259 0 0 0 0 0 0 0) (word 1395491237 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 484786259 0 0 0 0 0 0 0 484786259 0 0 0 0 0 0 0 1395491237 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1951Value
def ProductNode1952 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1951
theorem ProductNode1952Value : ProductNode1952 = (word 643498827 0 0 0 0 0 0 0) := by
  unfold ProductNode1952
  rw [ProductNode1951Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1395491237 0 0 0 0 0 0 0 643498827 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1952Value
def ProductNode1953 : WideExact := ProductNode1952 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1953Value : ProductNode1953 = (word 643498826 0 0 0 0 0 0 0) := by
  unfold ProductNode1953
  rw [ProductNode1952Value]
  exact product_sub (word 643498827 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 643498826 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 643498826 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 643498827 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1953Value
def ProductNode1954 : WideExact := ProductNode1953 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1954Value : ProductNode1954 = (word 643498825 0 0 0 0 0 0 0) := by
  unfold ProductNode1954
  rw [ProductNode1953Value]
  exact product_sub (word 643498826 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 643498825 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 643498825 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 643498826 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1954Value
def ProductNode1955 : WideExact := (LiteralOpeningView.eK Final05Point) * ProductNode1954
theorem ProductNode1955Value : ProductNode1955 = (word 203885791 2084258447 1549702852 1234539940 0 0 0 0) := by
  unfold ProductNode1955
  rw [show (LiteralOpeningView.eK Final05Point) = (word 639854340 1505613629 721457992 715650501 0 0 0 0) from rfl]
  rw [ProductNode1954Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 643498825 0 0 0 0 0 0 0 203885791 2084258447 1549702852 1234539940 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1955Value
def ProductNode1956 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1955
theorem ProductNode1956Value : ProductNode1956 = (word 203885792 2084258447 1549702852 1234539940 0 0 0 0) := by
  unfold ProductNode1956
  rw [ProductNode1955Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 203885791 2084258447 1549702852 1234539940 0 0 0 0 203885792 2084258447 1549702852 1234539940 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1956Value
def ProductNode1957 : WideExact := ProductNode1953 ^ 0
theorem ProductNode1957Value : ProductNode1957 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1957
  rw [ProductNode1953Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1957Value
def ProductNode1958 : WideExact := ProductNode1953 ^ 1
theorem ProductNode1958Value : ProductNode1958 = (word 643498826 0 0 0 0 0 0 0) := by
  unfold ProductNode1958
  have hp := ProductNode1957Value
  change (ProductNode1953) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1953Value] at hp
  rw [ProductNode1953Value]
  exact product_power (word 643498826 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 643498826 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 643498826 0 0 0 0 0 0 0 643498826 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1958Value
def ProductNode1959 : WideExact := ProductNode1953 ^ 2
theorem ProductNode1959Value : ProductNode1959 = (word 1512381454 0 0 0 0 0 0 0) := by
  unfold ProductNode1959
  have hp := ProductNode1958Value
  change (ProductNode1953) ^ 1 = (word 643498826 0 0 0 0 0 0 0) at hp
  rw [ProductNode1953Value] at hp
  rw [ProductNode1953Value]
  exact product_power (word 643498826 0 0 0 0 0 0 0) (word 643498826 0 0 0 0 0 0 0) (word 1512381454 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 643498826 0 0 0 0 0 0 0 643498826 0 0 0 0 0 0 0 1512381454 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1959Value
def ProductNode1960 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1959
theorem ProductNode1960Value : ProductNode1960 = (word 877279261 0 0 0 0 0 0 0) := by
  unfold ProductNode1960
  rw [ProductNode1959Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1512381454 0 0 0 0 0 0 0 877279261 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1960Value
def ProductNode1961 : WideExact := ProductNode1960 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1961Value : ProductNode1961 = (word 877279260 0 0 0 0 0 0 0) := by
  unfold ProductNode1961
  rw [ProductNode1960Value]
  exact product_sub (word 877279261 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 877279260 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 877279260 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 877279261 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1961Value
def ProductNode1962 : WideExact := ProductNode1956 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode1962Value : ProductNode1962 = (word 203885792 2084258447 1549702852 1234539940 0 0 0 0) := by
  unfold ProductNode1962
  rw [ProductNode1956Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode1962Value
def ProductNode1963 : WideExact := ProductNode1948 * ProductNode1962
theorem ProductNode1963Value : ProductNode1963 = (word 1298489248 571671371 246238681 2093971036 0 0 0 0) := by
  unfold ProductNode1963
  rw [ProductNode1948Value,ProductNode1962Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 451926753 1989301752 2121462667 282699970 0 0 0 0 203885792 2084258447 1549702852 1234539940 0 0 0 0 1298489248 571671371 246238681 2093971036 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1963Value
def ProductNode1964 : WideExact := ProductNode1940 * ProductNode1963
theorem ProductNode1964Value : ProductNode1964 = (word 1948323990 389964887 636347948 1531778392 0 0 0 0) := by
  unfold ProductNode1964
  rw [ProductNode1940Value,ProductNode1963Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 67010964 686448629 202068201 201105139 0 0 0 0 1298489248 571671371 246238681 2093971036 0 0 0 0 1948323990 389964887 636347948 1531778392 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1964Value
def ProductNode1965 : WideExact := ProductNode1932 * ProductNode1964
theorem ProductNode1965Value : ProductNode1965 = (word 1690070801 119635087 767755823 633611610 0 0 0 0) := by
  unfold ProductNode1965
  rw [ProductNode1932Value,ProductNode1964Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1831691154 1348559088 832481225 1162757447 0 0 0 0 1948323990 389964887 636347948 1531778392 0 0 0 0 1690070801 119635087 767755823 633611610 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1965Value
def ProductNode1966 : WideExact := ProductNode1924 * ProductNode1965
theorem ProductNode1966Value : ProductNode1966 = (word 1567006755 149515868 995171264 15389377 0 0 0 0) := by
  unfold ProductNode1966
  rw [ProductNode1924Value,ProductNode1965Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1160683296 211172526 274200675 1453329107 0 0 0 0 1690070801 119635087 767755823 633611610 0 0 0 0 1567006755 149515868 995171264 15389377 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1966Value
def ProductNode1967 : WideExact := ProductNode1916 * ProductNode1966
theorem ProductNode1967Value : ProductNode1967 = (word 252296400 1521560397 1411385321 1027683135 0 0 0 0) := by
  unfold ProductNode1967
  rw [ProductNode1916Value,ProductNode1966Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 986315481 373787910 1419916745 761968759 0 0 0 0 1567006755 149515868 995171264 15389377 0 0 0 0 252296400 1521560397 1411385321 1027683135 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1967Value
def ProductNode1968 : WideExact := (word 411529672 0 0 0 0 0 0 0) ^ 0
theorem ProductNode1968Value : ProductNode1968 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1968
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1968Value
def ProductNode1969 : WideExact := (word 411529672 0 0 0 0 0 0 0) ^ 1
theorem ProductNode1969Value : ProductNode1969 = (word 411529672 0 0 0 0 0 0 0) := by
  unfold ProductNode1969
  have hp := ProductNode1968Value
  change ((word 411529672 0 0 0 0 0 0 0)) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 411529672 0 0 0 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  exact product_power (word 411529672 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 411529672 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 411529672 0 0 0 0 0 0 0 411529672 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1969Value
def ProductNode1970 : WideExact := (word 411529672 0 0 0 0 0 0 0) ^ 2
theorem ProductNode1970Value : ProductNode1970 = (word 943031869 0 0 0 0 0 0 0) := by
  unfold ProductNode1970
  have hp := ProductNode1969Value
  change ((word 411529672 0 0 0 0 0 0 0)) ^ 1 = (word 411529672 0 0 0 0 0 0 0) at hp
  change (word 411529672 0 0 0 0 0 0 0) ^ 1 = (word 411529672 0 0 0 0 0 0 0) at hp
  exact product_power (word 411529672 0 0 0 0 0 0 0) (word 411529672 0 0 0 0 0 0 0) (word 943031869 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 411529672 0 0 0 0 0 0 0 411529672 0 0 0 0 0 0 0 943031869 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1970Value
def ProductNode1971 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1970
theorem ProductNode1971Value : ProductNode1971 = (word 1886063738 0 0 0 0 0 0 0) := by
  unfold ProductNode1971
  rw [ProductNode1970Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 943031869 0 0 0 0 0 0 0 1886063738 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1971Value
def ProductNode1972 : WideExact := ProductNode1971 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1972Value : ProductNode1972 = (word 1886063737 0 0 0 0 0 0 0) := by
  unfold ProductNode1972
  rw [ProductNode1971Value]
  exact product_sub (word 1886063738 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1886063737 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1886063737 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1886063738 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1972Value
def ProductNode1973 : WideExact := ProductNode1972 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1973Value : ProductNode1973 = (word 1886063736 0 0 0 0 0 0 0) := by
  unfold ProductNode1973
  rw [ProductNode1972Value]
  exact product_sub (word 1886063737 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1886063736 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1886063736 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1886063737 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1973Value
def ProductNode1974 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode1973
theorem ProductNode1974Value : ProductNode1974 = (word 2123999246 1126122726 904854374 495855221 0 0 0 0) := by
  unfold ProductNode1974
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode1973Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 1886063736 0 0 0 0 0 0 0 2123999246 1126122726 904854374 495855221 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1974Value
def ProductNode1975 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1974
theorem ProductNode1975Value : ProductNode1975 = (word 2123999247 1126122726 904854374 495855221 0 0 0 0) := by
  unfold ProductNode1975
  rw [ProductNode1974Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2123999246 1126122726 904854374 495855221 0 0 0 0 2123999247 1126122726 904854374 495855221 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1975Value
def ProductNode1976 : WideExact := ProductNode1972 ^ 0
theorem ProductNode1976Value : ProductNode1976 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1976
  rw [ProductNode1972Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1976Value
def ProductNode1977 : WideExact := ProductNode1972 ^ 1
theorem ProductNode1977Value : ProductNode1977 = (word 1886063737 0 0 0 0 0 0 0) := by
  unfold ProductNode1977
  have hp := ProductNode1976Value
  change (ProductNode1972) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1972Value] at hp
  rw [ProductNode1972Value]
  exact product_power (word 1886063737 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1886063737 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1886063737 0 0 0 0 0 0 0 1886063737 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1977Value
def ProductNode1978 : WideExact := ProductNode1972 ^ 2
theorem ProductNode1978Value : ProductNode1978 = (word 813514892 0 0 0 0 0 0 0) := by
  unfold ProductNode1978
  have hp := ProductNode1977Value
  change (ProductNode1972) ^ 1 = (word 1886063737 0 0 0 0 0 0 0) at hp
  rw [ProductNode1972Value] at hp
  rw [ProductNode1972Value]
  exact product_power (word 1886063737 0 0 0 0 0 0 0) (word 1886063737 0 0 0 0 0 0 0) (word 813514892 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1886063737 0 0 0 0 0 0 0 1886063737 0 0 0 0 0 0 0 813514892 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1978Value
def ProductNode1979 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1978
theorem ProductNode1979Value : ProductNode1979 = (word 1627029784 0 0 0 0 0 0 0) := by
  unfold ProductNode1979
  rw [ProductNode1978Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 813514892 0 0 0 0 0 0 0 1627029784 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1979Value
def ProductNode1980 : WideExact := ProductNode1979 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1980Value : ProductNode1980 = (word 1627029783 0 0 0 0 0 0 0) := by
  unfold ProductNode1980
  rw [ProductNode1979Value]
  exact product_sub (word 1627029784 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1627029783 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1627029783 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1627029784 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1980Value
def ProductNode1981 : WideExact := ProductNode1980 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1981Value : ProductNode1981 = (word 1627029782 0 0 0 0 0 0 0) := by
  unfold ProductNode1981
  rw [ProductNode1980Value]
  exact product_sub (word 1627029783 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1627029782 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1627029782 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1627029783 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1981Value
def ProductNode1982 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode1981
theorem ProductNode1982Value : ProductNode1982 = (word 1852398677 1593471161 1632704319 25138863 0 0 0 0) := by
  unfold ProductNode1982
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode1981Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 1627029782 0 0 0 0 0 0 0 1852398677 1593471161 1632704319 25138863 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1982Value
def ProductNode1983 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1982
theorem ProductNode1983Value : ProductNode1983 = (word 1852398678 1593471161 1632704319 25138863 0 0 0 0) := by
  unfold ProductNode1983
  rw [ProductNode1982Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1852398677 1593471161 1632704319 25138863 0 0 0 0 1852398678 1593471161 1632704319 25138863 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1983Value
def ProductNode1984 : WideExact := ProductNode1980 ^ 0
theorem ProductNode1984Value : ProductNode1984 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1984
  rw [ProductNode1980Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1984Value
def ProductNode1985 : WideExact := ProductNode1980 ^ 1
theorem ProductNode1985Value : ProductNode1985 = (word 1627029783 0 0 0 0 0 0 0) := by
  unfold ProductNode1985
  have hp := ProductNode1984Value
  change (ProductNode1980) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1980Value] at hp
  rw [ProductNode1980Value]
  exact product_power (word 1627029783 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1627029783 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1627029783 0 0 0 0 0 0 0 1627029783 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1985Value
def ProductNode1986 : WideExact := ProductNode1980 ^ 2
theorem ProductNode1986Value : ProductNode1986 = (word 1803410420 0 0 0 0 0 0 0) := by
  unfold ProductNode1986
  have hp := ProductNode1985Value
  change (ProductNode1980) ^ 1 = (word 1627029783 0 0 0 0 0 0 0) at hp
  rw [ProductNode1980Value] at hp
  rw [ProductNode1980Value]
  exact product_power (word 1627029783 0 0 0 0 0 0 0) (word 1627029783 0 0 0 0 0 0 0) (word 1803410420 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1627029783 0 0 0 0 0 0 0 1627029783 0 0 0 0 0 0 0 1803410420 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1986Value
def ProductNode1987 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1986
theorem ProductNode1987Value : ProductNode1987 = (word 1459337193 0 0 0 0 0 0 0) := by
  unfold ProductNode1987
  rw [ProductNode1986Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1803410420 0 0 0 0 0 0 0 1459337193 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1987Value
def ProductNode1988 : WideExact := ProductNode1987 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1988Value : ProductNode1988 = (word 1459337192 0 0 0 0 0 0 0) := by
  unfold ProductNode1988
  rw [ProductNode1987Value]
  exact product_sub (word 1459337193 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1459337192 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1459337192 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1459337193 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1988Value
def ProductNode1989 : WideExact := ProductNode1988 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1989Value : ProductNode1989 = (word 1459337191 0 0 0 0 0 0 0) := by
  unfold ProductNode1989
  rw [ProductNode1988Value]
  exact product_sub (word 1459337192 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1459337191 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1459337191 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1459337192 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1989Value
def ProductNode1990 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode1989
theorem ProductNode1990Value : ProductNode1990 = (word 1256269936 1738327298 1791705231 1606707250 0 0 0 0) := by
  unfold ProductNode1990
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode1989Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 1459337191 0 0 0 0 0 0 0 1256269936 1738327298 1791705231 1606707250 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1990Value
def ProductNode1991 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1990
theorem ProductNode1991Value : ProductNode1991 = (word 1256269937 1738327298 1791705231 1606707250 0 0 0 0) := by
  unfold ProductNode1991
  rw [ProductNode1990Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1256269936 1738327298 1791705231 1606707250 0 0 0 0 1256269937 1738327298 1791705231 1606707250 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1991Value
def ProductNode1992 : WideExact := ProductNode1988 ^ 0
theorem ProductNode1992Value : ProductNode1992 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1992
  rw [ProductNode1988Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1992Value
def ProductNode1993 : WideExact := ProductNode1988 ^ 1
theorem ProductNode1993Value : ProductNode1993 = (word 1459337192 0 0 0 0 0 0 0) := by
  unfold ProductNode1993
  have hp := ProductNode1992Value
  change (ProductNode1988) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1988Value] at hp
  rw [ProductNode1988Value]
  exact product_power (word 1459337192 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1459337192 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1459337192 0 0 0 0 0 0 0 1459337192 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1993Value
def ProductNode1994 : WideExact := ProductNode1988 ^ 2
theorem ProductNode1994Value : ProductNode1994 = (word 1076473956 0 0 0 0 0 0 0) := by
  unfold ProductNode1994
  have hp := ProductNode1993Value
  change (ProductNode1988) ^ 1 = (word 1459337192 0 0 0 0 0 0 0) at hp
  rw [ProductNode1988Value] at hp
  rw [ProductNode1988Value]
  exact product_power (word 1459337192 0 0 0 0 0 0 0) (word 1459337192 0 0 0 0 0 0 0) (word 1076473956 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1459337192 0 0 0 0 0 0 0 1459337192 0 0 0 0 0 0 0 1076473956 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1994Value
def ProductNode1995 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1994
theorem ProductNode1995Value : ProductNode1995 = (word 5464265 0 0 0 0 0 0 0) := by
  unfold ProductNode1995
  rw [ProductNode1994Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1076473956 0 0 0 0 0 0 0 5464265 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1995Value
def ProductNode1996 : WideExact := ProductNode1995 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1996Value : ProductNode1996 = (word 5464264 0 0 0 0 0 0 0) := by
  unfold ProductNode1996
  rw [ProductNode1995Value]
  exact product_sub (word 5464265 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 5464264 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 5464264 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 5464265 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1996Value
def ProductNode1997 : WideExact := ProductNode1996 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1997Value : ProductNode1997 = (word 5464263 0 0 0 0 0 0 0) := by
  unfold ProductNode1997
  rw [ProductNode1996Value]
  exact product_sub (word 5464264 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 5464263 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 5464263 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 5464264 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1997Value
def ProductNode1998 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode1997
theorem ProductNode1998Value : ProductNode1998 = (word 719509866 918265974 669548587 2126210232 0 0 0 0) := by
  unfold ProductNode1998
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode1997Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 5464263 0 0 0 0 0 0 0 719509866 918265974 669548587 2126210232 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1998Value
def ProductNode1999 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1998
theorem ProductNode1999Value : ProductNode1999 = (word 719509867 918265974 669548587 2126210232 0 0 0 0) := by
  unfold ProductNode1999
  rw [ProductNode1998Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 719509866 918265974 669548587 2126210232 0 0 0 0 719509867 918265974 669548587 2126210232 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1999Value
def ProductNode2000 : WideExact := ProductNode1996 ^ 0
theorem ProductNode2000Value : ProductNode2000 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2000
  rw [ProductNode1996Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2000Value
def ProductNode2001 : WideExact := ProductNode1996 ^ 1
theorem ProductNode2001Value : ProductNode2001 = (word 5464264 0 0 0 0 0 0 0) := by
  unfold ProductNode2001
  have hp := ProductNode2000Value
  change (ProductNode1996) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1996Value] at hp
  rw [ProductNode1996Value]
  exact product_power (word 5464264 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 5464264 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 5464264 0 0 0 0 0 0 0 5464264 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2001Value
def ProductNode2002 : WideExact := ProductNode1996 ^ 2
theorem ProductNode2002Value : ProductNode2002 = (word 1715917455 0 0 0 0 0 0 0) := by
  unfold ProductNode2002
  have hp := ProductNode2001Value
  change (ProductNode1996) ^ 1 = (word 5464264 0 0 0 0 0 0 0) at hp
  rw [ProductNode1996Value] at hp
  rw [ProductNode1996Value]
  exact product_power (word 5464264 0 0 0 0 0 0 0) (word 5464264 0 0 0 0 0 0 0) (word 1715917455 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 5464264 0 0 0 0 0 0 0 5464264 0 0 0 0 0 0 0 1715917455 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2002Value
def ProductNode2003 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2002
theorem ProductNode2003Value : ProductNode2003 = (word 1284351263 0 0 0 0 0 0 0) := by
  unfold ProductNode2003
  rw [ProductNode2002Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1715917455 0 0 0 0 0 0 0 1284351263 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2003Value
def ProductNode2004 : WideExact := ProductNode2003 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2004Value : ProductNode2004 = (word 1284351262 0 0 0 0 0 0 0) := by
  unfold ProductNode2004
  rw [ProductNode2003Value]
  exact product_sub (word 1284351263 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1284351262 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1284351262 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1284351263 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2004Value
def ProductNode2005 : WideExact := ProductNode2004 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2005Value : ProductNode2005 = (word 1284351261 0 0 0 0 0 0 0) := by
  unfold ProductNode2005
  rw [ProductNode2004Value]
  exact product_sub (word 1284351262 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1284351261 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1284351261 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1284351262 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2005Value
def ProductNode2006 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode2005
theorem ProductNode2006Value : ProductNode2006 = (word 2013019415 956848942 1135336325 1257185894 0 0 0 0) := by
  unfold ProductNode2006
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode2005Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 1284351261 0 0 0 0 0 0 0 2013019415 956848942 1135336325 1257185894 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2006Value
def ProductNode2007 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2006
theorem ProductNode2007Value : ProductNode2007 = (word 2013019416 956848942 1135336325 1257185894 0 0 0 0) := by
  unfold ProductNode2007
  rw [ProductNode2006Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 2013019415 956848942 1135336325 1257185894 0 0 0 0 2013019416 956848942 1135336325 1257185894 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2007Value
def ProductNode2008 : WideExact := ProductNode2004 ^ 0
theorem ProductNode2008Value : ProductNode2008 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2008
  rw [ProductNode2004Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2008Value
def ProductNode2009 : WideExact := ProductNode2004 ^ 1
theorem ProductNode2009Value : ProductNode2009 = (word 1284351262 0 0 0 0 0 0 0) := by
  unfold ProductNode2009
  have hp := ProductNode2008Value
  change (ProductNode2004) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2004Value] at hp
  rw [ProductNode2004Value]
  exact product_power (word 1284351262 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1284351262 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1284351262 0 0 0 0 0 0 0 1284351262 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2009Value
def ProductNode2010 : WideExact := ProductNode2004 ^ 2
theorem ProductNode2010Value : ProductNode2010 = (word 1263829078 0 0 0 0 0 0 0) := by
  unfold ProductNode2010
  have hp := ProductNode2009Value
  change (ProductNode2004) ^ 1 = (word 1284351262 0 0 0 0 0 0 0) at hp
  rw [ProductNode2004Value] at hp
  rw [ProductNode2004Value]
  exact product_power (word 1284351262 0 0 0 0 0 0 0) (word 1284351262 0 0 0 0 0 0 0) (word 1263829078 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1284351262 0 0 0 0 0 0 0 1284351262 0 0 0 0 0 0 0 1263829078 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2010Value
def ProductNode2011 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2010
theorem ProductNode2011Value : ProductNode2011 = (word 380174509 0 0 0 0 0 0 0) := by
  unfold ProductNode2011
  rw [ProductNode2010Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1263829078 0 0 0 0 0 0 0 380174509 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2011Value
def ProductNode2012 : WideExact := ProductNode2011 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2012Value : ProductNode2012 = (word 380174508 0 0 0 0 0 0 0) := by
  unfold ProductNode2012
  rw [ProductNode2011Value]
  exact product_sub (word 380174509 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 380174508 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 380174508 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 380174509 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2012Value
def ProductNode2013 : WideExact := ProductNode2012 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2013Value : ProductNode2013 = (word 380174507 0 0 0 0 0 0 0) := by
  unfold ProductNode2013
  rw [ProductNode2012Value]
  exact product_sub (word 380174508 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 380174507 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 380174507 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 380174508 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2013Value
def ProductNode2014 : WideExact := (LiteralOpeningView.eK Final05Point) * ProductNode2013
theorem ProductNode2014Value : ProductNode2014 = (word 1510621265 1459020763 730284388 852187856 0 0 0 0) := by
  unfold ProductNode2014
  rw [show (LiteralOpeningView.eK Final05Point) = (word 639854340 1505613629 721457992 715650501 0 0 0 0) from rfl]
  rw [ProductNode2013Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 380174507 0 0 0 0 0 0 0 1510621265 1459020763 730284388 852187856 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2014Value
def ProductNode2015 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode2014
theorem ProductNode2015Value : ProductNode2015 = (word 1510621266 1459020763 730284388 852187856 0 0 0 0) := by
  unfold ProductNode2015
  rw [ProductNode2014Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1510621265 1459020763 730284388 852187856 0 0 0 0 1510621266 1459020763 730284388 852187856 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2015Value
def ProductNode2016 : WideExact := ProductNode2012 ^ 0
theorem ProductNode2016Value : ProductNode2016 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode2016
  rw [ProductNode2012Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode2016Value
def ProductNode2017 : WideExact := ProductNode2012 ^ 1
theorem ProductNode2017Value : ProductNode2017 = (word 380174508 0 0 0 0 0 0 0) := by
  unfold ProductNode2017
  have hp := ProductNode2016Value
  change (ProductNode2012) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode2012Value] at hp
  rw [ProductNode2012Value]
  exact product_power (word 380174508 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 380174508 0 0 0 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 380174508 0 0 0 0 0 0 0 380174508 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2017Value
def ProductNode2018 : WideExact := ProductNode2012 ^ 2
theorem ProductNode2018Value : ProductNode2018 = (word 1998285550 0 0 0 0 0 0 0) := by
  unfold ProductNode2018
  have hp := ProductNode2017Value
  change (ProductNode2012) ^ 1 = (word 380174508 0 0 0 0 0 0 0) at hp
  rw [ProductNode2012Value] at hp
  rw [ProductNode2012Value]
  exact product_power (word 380174508 0 0 0 0 0 0 0) (word 380174508 0 0 0 0 0 0 0) (word 1998285550 0 0 0 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 380174508 0 0 0 0 0 0 0 380174508 0 0 0 0 0 0 0 1998285550 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode2018Value
def ProductNode2019 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode2018
theorem ProductNode2019Value : ProductNode2019 = (word 1849087453 0 0 0 0 0 0 0) := by
  unfold ProductNode2019
  rw [ProductNode2018Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1998285550 0 0 0 0 0 0 0 1849087453 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2019Value
def ProductNode2020 : WideExact := ProductNode2019 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode2020Value : ProductNode2020 = (word 1849087452 0 0 0 0 0 0 0) := by
  unfold ProductNode2020
  rw [ProductNode2019Value]
  exact product_sub (word 1849087453 0 0 0 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1849087452 0 0 0 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1849087452 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1849087453 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode2020Value
def ProductNode2021 : WideExact := ProductNode2015 * (word 1 0 0 0 0 0 0 0)
theorem ProductNode2021Value : ProductNode2021 = (word 1510621266 1459020763 730284388 852187856 0 0 0 0) := by
  unfold ProductNode2021
  rw [ProductNode2015Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode2021Value
def ProductNode2022 : WideExact := ProductNode2007 * ProductNode2021
theorem ProductNode2022Value : ProductNode2022 = (word 1257144004 2013679472 692459918 209386059 0 0 0 0) := by
  unfold ProductNode2022
  rw [ProductNode2007Value,ProductNode2021Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2013019416 956848942 1135336325 1257185894 0 0 0 0 1510621266 1459020763 730284388 852187856 0 0 0 0 1257144004 2013679472 692459918 209386059 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2022Value
def ProductNode2023 : WideExact := ProductNode1999 * ProductNode2022
theorem ProductNode2023Value : ProductNode2023 = (word 1938962228 444288268 488640929 681357281 0 0 0 0) := by
  unfold ProductNode2023
  rw [ProductNode1999Value,ProductNode2022Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 719509867 918265974 669548587 2126210232 0 0 0 0 1257144004 2013679472 692459918 209386059 0 0 0 0 1938962228 444288268 488640929 681357281 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2023Value
def ProductNode2024 : WideExact := ProductNode1991 * ProductNode2023
theorem ProductNode2024Value : ProductNode2024 = (word 1667093209 193010121 1084668961 1202407455 0 0 0 0) := by
  unfold ProductNode2024
  rw [ProductNode1991Value,ProductNode2023Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1256269937 1738327298 1791705231 1606707250 0 0 0 0 1938962228 444288268 488640929 681357281 0 0 0 0 1667093209 193010121 1084668961 1202407455 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode2024Value
end AspisRefine.PinnedArithmetic
