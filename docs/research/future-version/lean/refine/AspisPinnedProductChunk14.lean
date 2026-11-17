import AspisPinnedProductChunk13
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1
attribute [local irreducible] word
def ProductNode1050 : WideExact := ProductNode1043 + ProductNode1049
theorem ProductNode1050Value : ProductNode1050 = (word 1791202231 1411685824 299761454 1957862347 397099424 1443870340 177972043 485883045) := by
  unfold ProductNode1050
  rw [ProductNode1043Value,ProductNode1049Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 150702756 905420337 1081437743 2044829887 2102958278 397727109 322278598 2105852378 1 0 0 0 0 0 0 0 1640499475 506265487 1365807358 2060516107 441624793 1046143231 2003177092 527514314 1791202231 1411685824 299761454 1957862347 397099424 1443870340 177972043 485883045
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1050Value
def ProductNode1051 : WideExact := (AspisR1.RoundPairing.quarter) * ProductNode0770
theorem ProductNode1051Value : ProductNode1051 = (word 1021330282 68379914 1795030651 243400919 200250097 1949487028 2040020251 1034846173) := by
  unfold ProductNode1051
  rw [QuarterValue,ProductNode0770Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 536870912 0 0 0 0 0 0 0 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045 1021330282 68379914 1795030651 243400919 200250097 1949487028 2040020251 1034846173
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1051Value
def ProductNode1052 : WideExact := (TerminalChallenges ⟨23,by omega⟩) ^ 9
theorem ProductNode1052Value : ProductNode1052 = (word 885735998 716549556 377010034 751480462 0 0 0 0) := by
  unfold ProductNode1052
  have hp := ProductNode1048Value
  change (TerminalChallenges ⟨23,by omega⟩) ^ 8 = (word 1905349737 464960696 519275660 304669079 0 0 0 0) at hp
  change (word 1285111356 318736469 67293026 2127609548 0 0 0 0) ^ 8 = (word 1905349737 464960696 519275660 304669079 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨23,by omega⟩) = (word 1285111356 318736469 67293026 2127609548 0 0 0 0) from rfl]
  exact product_power _ _ _ 8 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1905349737 464960696 519275660 304669079 0 0 0 0 1285111356 318736469 67293026 2127609548 0 0 0 0 885735998 716549556 377010034 751480462 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1052Value
def ProductNode1053 : WideExact := (TerminalChallenges ⟨23,by omega⟩) ^ 10
theorem ProductNode1053Value : ProductNode1053 = (word 1229018201 1733839908 1701731551 1785804804 0 0 0 0) := by
  unfold ProductNode1053
  have hp := ProductNode1052Value
  change (TerminalChallenges ⟨23,by omega⟩) ^ 9 = (word 885735998 716549556 377010034 751480462 0 0 0 0) at hp
  change (word 1285111356 318736469 67293026 2127609548 0 0 0 0) ^ 9 = (word 885735998 716549556 377010034 751480462 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨23,by omega⟩) = (word 1285111356 318736469 67293026 2127609548 0 0 0 0) from rfl]
  exact product_power _ _ _ 9 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 885735998 716549556 377010034 751480462 0 0 0 0 1285111356 318736469 67293026 2127609548 0 0 0 0 1229018201 1733839908 1701731551 1785804804 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1053Value
def ProductNode1054 : WideExact := (TerminalChallenges ⟨23,by omega⟩) ^ 11
theorem ProductNode1054Value : ProductNode1054 = (word 1187339150 1046778805 1608820417 1925932689 0 0 0 0) := by
  unfold ProductNode1054
  have hp := ProductNode1053Value
  change (TerminalChallenges ⟨23,by omega⟩) ^ 10 = (word 1229018201 1733839908 1701731551 1785804804 0 0 0 0) at hp
  change (word 1285111356 318736469 67293026 2127609548 0 0 0 0) ^ 10 = (word 1229018201 1733839908 1701731551 1785804804 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨23,by omega⟩) = (word 1285111356 318736469 67293026 2127609548 0 0 0 0) from rfl]
  exact product_power _ _ _ 10 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1229018201 1733839908 1701731551 1785804804 0 0 0 0 1285111356 318736469 67293026 2127609548 0 0 0 0 1187339150 1046778805 1608820417 1925932689 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1054Value
def ProductNode1055 : WideExact := (TerminalChallenges ⟨23,by omega⟩) ^ 12
theorem ProductNode1055Value : ProductNode1055 = (word 438999986 2025590215 1484280581 1910459405 0 0 0 0) := by
  unfold ProductNode1055
  have hp := ProductNode1054Value
  change (TerminalChallenges ⟨23,by omega⟩) ^ 11 = (word 1187339150 1046778805 1608820417 1925932689 0 0 0 0) at hp
  change (word 1285111356 318736469 67293026 2127609548 0 0 0 0) ^ 11 = (word 1187339150 1046778805 1608820417 1925932689 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨23,by omega⟩) = (word 1285111356 318736469 67293026 2127609548 0 0 0 0) from rfl]
  exact product_power _ _ _ 11 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1187339150 1046778805 1608820417 1925932689 0 0 0 0 1285111356 318736469 67293026 2127609548 0 0 0 0 438999986 2025590215 1484280581 1910459405 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1055Value
def ProductNode1056 : WideExact := ProductNode1051 * ProductNode1055
theorem ProductNode1056Value : ProductNode1056 = (word 182176453 2079934600 1589550722 1548342013 949443041 1558553654 1923467633 804378275) := by
  unfold ProductNode1056
  rw [ProductNode1051Value,ProductNode1055Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1021330282 68379914 1795030651 243400919 200250097 1949487028 2040020251 1034846173 438999986 2025590215 1484280581 1910459405 0 0 0 0 182176453 2079934600 1589550722 1548342013 949443041 1558553654 1923467633 804378275
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1056Value
def ProductNode1057 : WideExact := ProductNode1050 + ProductNode1056
theorem ProductNode1057Value : ProductNode1057 = (word 1973378684 1344136777 1889312176 1358720713 1346542465 854940347 2101439676 1290261320) := by
  unfold ProductNode1057
  rw [ProductNode1050Value,ProductNode1056Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1791202231 1411685824 299761454 1957862347 397099424 1443870340 177972043 485883045 1 0 0 0 0 0 0 0 182176453 2079934600 1589550722 1548342013 949443041 1558553654 1923467633 804378275 1973378684 1344136777 1889312176 1358720713 1346542465 854940347 2101439676 1290261320
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1057Value
def ProductNode1058 : WideExact := ProductNode1037 * ProductNode1057
theorem ProductNode1058Value : ProductNode1058 = (word 2140108674 1580558896 1580183993 490142065 190663337 218425181 1734026848 1444475239) := by
  unfold ProductNode1058
  rw [ProductNode1037Value,ProductNode1057Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 692928481 536062797 1476340270 176120957 208516934 1890732044 1549995202 724763003 1973378684 1344136777 1889312176 1358720713 1346542465 854940347 2101439676 1290261320 2140108674 1580558896 1580183993 490142065 190663337 218425181 1734026848 1444475239
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1058Value
def ProductNode1059 : WideExact := ProductNode1037 * ProductNode1050
theorem ProductNode1059Value : ProductNode1059 = (word 139321456 824666915 1087587621 1020477977 1164182770 1985835046 1048528952 1511366693) := by
  unfold ProductNode1059
  rw [ProductNode1037Value,ProductNode1050Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 692928481 536062797 1476340270 176120957 208516934 1890732044 1549995202 724763003 1791202231 1411685824 299761454 1957862347 397099424 1443870340 177972043 485883045 139321456 824666915 1087587621 1020477977 1164182770 1985835046 1048528952 1511366693
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1059Value
def ProductNode1060 : WideExact := (TerminalChallenges ⟨23,by omega⟩) ^ 13
theorem ProductNode1060Value : ProductNode1060 = (word 896748015 916013786 417326215 1885087298 0 0 0 0) := by
  unfold ProductNode1060
  have hp := ProductNode1055Value
  change (TerminalChallenges ⟨23,by omega⟩) ^ 12 = (word 438999986 2025590215 1484280581 1910459405 0 0 0 0) at hp
  change (word 1285111356 318736469 67293026 2127609548 0 0 0 0) ^ 12 = (word 438999986 2025590215 1484280581 1910459405 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨23,by omega⟩) = (word 1285111356 318736469 67293026 2127609548 0 0 0 0) from rfl]
  exact product_power _ _ _ 12 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 438999986 2025590215 1484280581 1910459405 0 0 0 0 1285111356 318736469 67293026 2127609548 0 0 0 0 896748015 916013786 417326215 1885087298 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1060Value
def ProductNode1061 : WideExact := (TerminalChallenges ⟨23,by omega⟩) ^ 14
theorem ProductNode1061Value : ProductNode1061 = (word 798753110 1617249994 495668157 209435418 0 0 0 0) := by
  unfold ProductNode1061
  have hp := ProductNode1060Value
  change (TerminalChallenges ⟨23,by omega⟩) ^ 13 = (word 896748015 916013786 417326215 1885087298 0 0 0 0) at hp
  change (word 1285111356 318736469 67293026 2127609548 0 0 0 0) ^ 13 = (word 896748015 916013786 417326215 1885087298 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨23,by omega⟩) = (word 1285111356 318736469 67293026 2127609548 0 0 0 0) from rfl]
  exact product_power _ _ _ 13 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 896748015 916013786 417326215 1885087298 0 0 0 0 1285111356 318736469 67293026 2127609548 0 0 0 0 798753110 1617249994 495668157 209435418 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1061Value
def ProductNode1062 : WideExact := (TerminalChallenges ⟨23,by omega⟩) ^ 15
theorem ProductNode1062Value : ProductNode1062 = (word 851515388 673373894 1971131908 1533706278 0 0 0 0) := by
  unfold ProductNode1062
  have hp := ProductNode1061Value
  change (TerminalChallenges ⟨23,by omega⟩) ^ 14 = (word 798753110 1617249994 495668157 209435418 0 0 0 0) at hp
  change (word 1285111356 318736469 67293026 2127609548 0 0 0 0) ^ 14 = (word 798753110 1617249994 495668157 209435418 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨23,by omega⟩) = (word 1285111356 318736469 67293026 2127609548 0 0 0 0) from rfl]
  exact product_power _ _ _ 14 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 798753110 1617249994 495668157 209435418 0 0 0 0 1285111356 318736469 67293026 2127609548 0 0 0 0 851515388 673373894 1971131908 1533706278 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1062Value
def ProductNode1063 : WideExact := (TerminalChallenges ⟨23,by omega⟩) ^ 16
theorem ProductNode1063Value : ProductNode1063 = (word 1454069108 944562326 1570221920 1779357103 0 0 0 0) := by
  unfold ProductNode1063
  have hp := ProductNode1062Value
  change (TerminalChallenges ⟨23,by omega⟩) ^ 15 = (word 851515388 673373894 1971131908 1533706278 0 0 0 0) at hp
  change (word 1285111356 318736469 67293026 2127609548 0 0 0 0) ^ 15 = (word 851515388 673373894 1971131908 1533706278 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨23,by omega⟩) = (word 1285111356 318736469 67293026 2127609548 0 0 0 0) from rfl]
  exact product_power _ _ _ 15 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 851515388 673373894 1971131908 1533706278 0 0 0 0 1285111356 318736469 67293026 2127609548 0 0 0 0 1454069108 944562326 1570221920 1779357103 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1063Value
def ProductNode1064 : WideExact := ProductNode1059 * ProductNode1063
theorem ProductNode1064Value : ProductNode1064 = (word 958942882 1479509071 680081745 300870479 292284696 1492770849 1358988737 1433619066) := by
  unfold ProductNode1064
  rw [ProductNode1059Value,ProductNode1063Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 139321456 824666915 1087587621 1020477977 1164182770 1985835046 1048528952 1511366693 1454069108 944562326 1570221920 1779357103 0 0 0 0 958942882 1479509071 680081745 300870479 292284696 1492770849 1358988737 1433619066
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1064Value
def ProductNode1065 : WideExact := ProductNode0761 * (TerminalChallenges ⟨24,by omega⟩)
theorem ProductNode1065Value : ProductNode1065 = (word 163659946 927086793 1854795068 1773036119 2078485758 767578249 427969956 1032406029) := by
  unfold ProductNode1065
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  rw [ProductNode0761Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1334999239 990956020 1916508451 1378833822 678269772 363014294 1614212385 1347683965 1670970354 1832283886 2084695798 1122047282 0 0 0 0 163659946 927086793 1854795068 1773036119 2078485758 767578249 427969956 1032406029
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1065Value
def ProductNode1066 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1065
theorem ProductNode1066Value : ProductNode1066 = (word 163659947 927086793 1854795068 1773036119 2078485758 767578249 427969956 1032406029) := by
  unfold ProductNode1066
  rw [ProductNode1065Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 163659946 927086793 1854795068 1773036119 2078485758 767578249 427969956 1032406029 163659947 927086793 1854795068 1773036119 2078485758 767578249 427969956 1032406029
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1066Value
def ProductNode1067 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 0
theorem ProductNode1067Value : ProductNode1067 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1067
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1067Value
def ProductNode1068 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 1
theorem ProductNode1068Value : ProductNode1068 = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) := by
  unfold ProductNode1068
  have hp := ProductNode1067Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1068Value
def ProductNode1069 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 2
theorem ProductNode1069Value : ProductNode1069 = (word 2113373276 92169638 1087018390 1683348625 0 0 0 0) := by
  unfold ProductNode1069
  have hp := ProductNode1068Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 1 = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 1 = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 2113373276 92169638 1087018390 1683348625 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1069Value
def ProductNode1070 : WideExact := ProductNode0760 * ProductNode1069
theorem ProductNode1070Value : ProductNode1070 = (word 1771204547 983401994 1574859507 2089426236 534233669 434685430 1953430876 1944627168) := by
  unfold ProductNode1070
  rw [ProductNode0760Value,ProductNode1069Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1744674869 445774812 204632107 744441728 1542353363 357997795 565234927 253761519 2113373276 92169638 1087018390 1683348625 0 0 0 0 1771204547 983401994 1574859507 2089426236 534233669 434685430 1953430876 1944627168
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1070Value
def ProductNode1071 : WideExact := ProductNode1066 + ProductNode1070
theorem ProductNode1071Value : ProductNode1071 = (word 1934864494 1910488787 1282170928 1714978708 465235780 1202263679 233917185 829549550) := by
  unfold ProductNode1071
  rw [ProductNode1066Value,ProductNode1070Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 163659947 927086793 1854795068 1773036119 2078485758 767578249 427969956 1032406029 1 0 0 0 0 0 0 0 1771204547 983401994 1574859507 2089426236 534233669 434685430 1953430876 1944627168 1934864494 1910488787 1282170928 1714978708 465235780 1202263679 233917185 829549550
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1071Value
def ProductNode1072 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 3
theorem ProductNode1072Value : ProductNode1072 = (word 607012258 1618496757 1469745496 141715243 0 0 0 0) := by
  unfold ProductNode1072
  have hp := ProductNode1069Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 2 = (word 2113373276 92169638 1087018390 1683348625 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 2 = (word 2113373276 92169638 1087018390 1683348625 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power _ _ _ 2 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 2113373276 92169638 1087018390 1683348625 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 607012258 1618496757 1469745496 141715243 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1072Value
def ProductNode1073 : WideExact := (Opening0Point) * ProductNode1072
theorem ProductNode1073Value : ProductNode1073 = (word 563806672 1787031273 615077367 1969187883 483853786 510259590 226342805 1378815586) := by
  unfold ProductNode1073
  rw [show (Opening0Point) = (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) from rfl]
  rw [ProductNode1072Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953 607012258 1618496757 1469745496 141715243 0 0 0 0 563806672 1787031273 615077367 1969187883 483853786 510259590 226342805 1378815586
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1073Value
def ProductNode1074 : WideExact := ProductNode1071 + ProductNode1073
theorem ProductNode1074Value : ProductNode1074 = (word 351187519 1550036413 1897248295 1536682944 949089566 1712523269 460259990 60881489) := by
  unfold ProductNode1074
  rw [ProductNode1071Value,ProductNode1073Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1934864494 1910488787 1282170928 1714978708 465235780 1202263679 233917185 829549550 1 0 0 0 0 0 0 0 563806672 1787031273 615077367 1969187883 483853786 510259590 226342805 1378815586 351187519 1550036413 1897248295 1536682944 949089566 1712523269 460259990 60881489
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1074Value
def ProductNode1075 : WideExact := (AspisR1.RoundPairing.quarter) * ProductNode1074
theorem ProductNode1075Value : ProductNode1075 = (word 1698409615 924380015 2084924809 384170736 1311014215 965001729 1188806821 552091284) := by
  unfold ProductNode1075
  rw [QuarterValue,ProductNode1074Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 536870912 0 0 0 0 0 0 0 351187519 1550036413 1897248295 1536682944 949089566 1712523269 460259990 60881489 1698409615 924380015 2084924809 384170736 1311014215 965001729 1188806821 552091284
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1075Value
def ProductNode1076 : WideExact := (AspisR1.RoundPairing.quarter) * (Opening1Point)
theorem ProductNode1076Value : ProductNode1076 = (word 1021330282 68379914 1795030651 243400919 200250097 1949487028 2040020251 1034846173) := by
  unfold ProductNode1076
  rw [show (Opening1Point) = (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) from rfl]
  rw [QuarterValue]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 536870912 0 0 0 0 0 0 0 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045 1021330282 68379914 1795030651 243400919 200250097 1949487028 2040020251 1034846173
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1076Value
def ProductNode1077 : WideExact := ProductNode1075 * ProductNode1076
theorem ProductNode1077Value : ProductNode1077 = (word 949361584 489086864 998687420 967248450 1552354257 132960660 1488300129 478592477) := by
  unfold ProductNode1077
  rw [ProductNode1075Value,ProductNode1076Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1698409615 924380015 2084924809 384170736 1311014215 965001729 1188806821 552091284 1021330282 68379914 1795030651 243400919 200250097 1949487028 2040020251 1034846173 949361584 489086864 998687420 967248450 1552354257 132960660 1488300129 478592477
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1077Value
def ProductNode1078 : WideExact := ProductNode1064 + ProductNode1077
theorem ProductNode1078Value : ProductNode1078 = (word 1908304466 1968595935 1678769165 1268118929 1844638953 1625731509 699805219 1912211543) := by
  unfold ProductNode1078
  rw [ProductNode1064Value,ProductNode1077Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 958942882 1479509071 680081745 300870479 292284696 1492770849 1358988737 1433619066 1 0 0 0 0 0 0 0 949361584 489086864 998687420 967248450 1552354257 132960660 1488300129 478592477 1908304466 1968595935 1678769165 1268118929 1844638953 1625731509 699805219 1912211543
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1078Value
def ProductNode1079 : WideExact := ProductNode1038 * ProductNode1067
theorem ProductNode1079Value : ProductNode1079 = (word 536870912 0 0 0 0 0 0 0) := by
  unfold ProductNode1079
  rw [ProductNode1038Value,ProductNode1067Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode1079Value
def ProductNode1080 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 4
theorem ProductNode1080Value : ProductNode1080 = (word 1141541708 1481617093 1847271460 711979483 0 0 0 0) := by
  unfold ProductNode1080
  have hp := ProductNode1072Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 3 = (word 607012258 1618496757 1469745496 141715243 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 3 = (word 607012258 1618496757 1469745496 141715243 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power _ _ _ 3 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 607012258 1618496757 1469745496 141715243 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 1141541708 1481617093 1847271460 711979483 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1080Value
def ProductNode1081 : WideExact := ProductNode1040 * ProductNode1080
theorem ProductNode1081Value : ProductNode1081 = (word 675968819 266649181 1798298047 2095814890 1156850168 1625443546 1263806696 41578247) := by
  unfold ProductNode1081
  rw [ProductNode1040Value,ProductNode1080Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1062639603 164416191 1705910656 873683626 2100282076 1749354947 404148373 1618883831 1141541708 1481617093 1847271460 711979483 0 0 0 0 675968819 266649181 1798298047 2095814890 1156850168 1625443546 1263806696 41578247
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1081Value
def ProductNode1082 : WideExact := ProductNode1079 + ProductNode1081
theorem ProductNode1082Value : ProductNode1082 = (word 1212839731 266649181 1798298047 2095814890 1156850168 1625443546 1263806696 41578247) := by
  unfold ProductNode1082
  rw [ProductNode1079Value,ProductNode1081Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 536870912 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 675968819 266649181 1798298047 2095814890 1156850168 1625443546 1263806696 41578247 1212839731 266649181 1798298047 2095814890 1156850168 1625443546 1263806696 41578247
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1082Value
def ProductNode1083 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 5
theorem ProductNode1083Value : ProductNode1083 = (word 7312671 39958270 1402603606 775240108 0 0 0 0) := by
  unfold ProductNode1083
  have hp := ProductNode1080Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 4 = (word 1141541708 1481617093 1847271460 711979483 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 4 = (word 1141541708 1481617093 1847271460 711979483 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power _ _ _ 4 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1141541708 1481617093 1847271460 711979483 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 7312671 39958270 1402603606 775240108 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1083Value
def ProductNode1084 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 6
theorem ProductNode1084Value : ProductNode1084 = (word 1973959817 1546019938 1568607052 1116066156 0 0 0 0) := by
  unfold ProductNode1084
  have hp := ProductNode1083Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 5 = (word 7312671 39958270 1402603606 775240108 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 5 = (word 7312671 39958270 1402603606 775240108 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power _ _ _ 5 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 7312671 39958270 1402603606 775240108 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 1973959817 1546019938 1568607052 1116066156 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1084Value
def ProductNode1085 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 7
theorem ProductNode1085Value : ProductNode1085 = (word 298325301 491721571 1795915356 264300532 0 0 0 0) := by
  unfold ProductNode1085
  have hp := ProductNode1084Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 6 = (word 1973959817 1546019938 1568607052 1116066156 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 6 = (word 1973959817 1546019938 1568607052 1116066156 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power _ _ _ 6 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1973959817 1546019938 1568607052 1116066156 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 298325301 491721571 1795915356 264300532 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1085Value
def ProductNode1086 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 8
theorem ProductNode1086Value : ProductNode1086 = (word 1655112773 244120847 1612214716 820782239 0 0 0 0) := by
  unfold ProductNode1086
  have hp := ProductNode1085Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 7 = (word 298325301 491721571 1795915356 264300532 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 7 = (word 298325301 491721571 1795915356 264300532 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power _ _ _ 7 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 298325301 491721571 1795915356 264300532 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 1655112773 244120847 1612214716 820782239 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1086Value
def ProductNode1087 : WideExact := ProductNode1044 * ProductNode1086
theorem ProductNode1087Value : ProductNode1087 = (word 112068568 2086676398 1186947990 1745162191 2078128180 572740917 1166961266 691588633) := by
  unfold ProductNode1087
  rw [ProductNode1044Value,ProductNode1086Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 875627239 1873706419 467461342 73732486 1724121208 1628532301 1162122336 1316826440 1655112773 244120847 1612214716 820782239 0 0 0 0 112068568 2086676398 1186947990 1745162191 2078128180 572740917 1166961266 691588633
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1087Value
def ProductNode1088 : WideExact := ProductNode1082 + ProductNode1087
theorem ProductNode1088Value : ProductNode1088 = (word 1324908299 205841932 837762390 1693493434 1087494701 50700816 283284315 733166880) := by
  unfold ProductNode1088
  rw [ProductNode1082Value,ProductNode1087Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1212839731 266649181 1798298047 2095814890 1156850168 1625443546 1263806696 41578247 1 0 0 0 0 0 0 0 112068568 2086676398 1186947990 1745162191 2078128180 572740917 1166961266 691588633 1324908299 205841932 837762390 1693493434 1087494701 50700816 283284315 733166880
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1088Value
def ProductNode1089 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 9
theorem ProductNode1089Value : ProductNode1089 = (word 2108237768 1057345728 119620508 867245183 0 0 0 0) := by
  unfold ProductNode1089
  have hp := ProductNode1086Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 8 = (word 1655112773 244120847 1612214716 820782239 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 8 = (word 1655112773 244120847 1612214716 820782239 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power _ _ _ 8 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1655112773 244120847 1612214716 820782239 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 2108237768 1057345728 119620508 867245183 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1089Value
def ProductNode1090 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 10
theorem ProductNode1090Value : ProductNode1090 = (word 1621585427 1136472922 41462494 1061816075 0 0 0 0) := by
  unfold ProductNode1090
  have hp := ProductNode1089Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 9 = (word 2108237768 1057345728 119620508 867245183 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 9 = (word 2108237768 1057345728 119620508 867245183 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power _ _ _ 9 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 2108237768 1057345728 119620508 867245183 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 1621585427 1136472922 41462494 1061816075 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1090Value
def ProductNode1091 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 11
theorem ProductNode1091Value : ProductNode1091 = (word 1587736277 1936011317 1113691231 390787284 0 0 0 0) := by
  unfold ProductNode1091
  have hp := ProductNode1090Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 10 = (word 1621585427 1136472922 41462494 1061816075 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 10 = (word 1621585427 1136472922 41462494 1061816075 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power _ _ _ 10 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1621585427 1136472922 41462494 1061816075 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 1587736277 1936011317 1113691231 390787284 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1091Value
def ProductNode1092 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 12
theorem ProductNode1092Value : ProductNode1092 = (word 333326677 2077800308 1895744101 1421280038 0 0 0 0) := by
  unfold ProductNode1092
  have hp := ProductNode1091Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 11 = (word 1587736277 1936011317 1113691231 390787284 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 11 = (word 1587736277 1936011317 1113691231 390787284 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power _ _ _ 11 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1587736277 1936011317 1113691231 390787284 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 333326677 2077800308 1895744101 1421280038 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1092Value
def ProductNode1093 : WideExact := ProductNode1051 * ProductNode1092
theorem ProductNode1093Value : ProductNode1093 = (word 530990867 1962450941 419081970 1445962249 1395118420 975821508 788121885 2026895136) := by
  unfold ProductNode1093
  rw [ProductNode1051Value,ProductNode1092Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1021330282 68379914 1795030651 243400919 200250097 1949487028 2040020251 1034846173 333326677 2077800308 1895744101 1421280038 0 0 0 0 530990867 1962450941 419081970 1445962249 1395118420 975821508 788121885 2026895136
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1093Value
def ProductNode1094 : WideExact := ProductNode1088 + ProductNode1093
theorem ProductNode1094Value : ProductNode1094 = (word 1855899166 20809226 1256844360 991972036 335129474 1026522324 1071406200 612578369) := by
  unfold ProductNode1094
  rw [ProductNode1088Value,ProductNode1093Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1324908299 205841932 837762390 1693493434 1087494701 50700816 283284315 733166880 1 0 0 0 0 0 0 0 530990867 1962450941 419081970 1445962249 1395118420 975821508 788121885 2026895136 1855899166 20809226 1256844360 991972036 335129474 1026522324 1071406200 612578369
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1094Value
def ProductNode1095 : WideExact := ProductNode1075 * ProductNode1094
theorem ProductNode1095Value : ProductNode1095 = (word 317080011 312172349 442682002 1782875272 1349936187 1976593080 1256276493 1336330258) := by
  unfold ProductNode1095
  rw [ProductNode1075Value,ProductNode1094Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1698409615 924380015 2084924809 384170736 1311014215 965001729 1188806821 552091284 1855899166 20809226 1256844360 991972036 335129474 1026522324 1071406200 612578369 317080011 312172349 442682002 1782875272 1349936187 1976593080 1256276493 1336330258
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1095Value
def ProductNode1096 : WideExact := ProductNode1095 * ProductNode1080
theorem ProductNode1096Value : ProductNode1096 = (word 2136277780 1306596505 420003151 611762920 174490959 243405909 574186441 476385337) := by
  unfold ProductNode1096
  rw [ProductNode1095Value,ProductNode1080Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 317080011 312172349 442682002 1782875272 1349936187 1976593080 1256276493 1336330258 1141541708 1481617093 1847271460 711979483 0 0 0 0 2136277780 1306596505 420003151 611762920 174490959 243405909 574186441 476385337
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1096Value
def ProductNode1097 : WideExact := ProductNode1075 * ProductNode1082
theorem ProductNode1097Value : ProductNode1097 = (word 1841534534 1847628671 689489995 1577211392 1031391476 1356402360 818586387 1173711655) := by
  unfold ProductNode1097
  rw [ProductNode1075Value,ProductNode1082Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1698409615 924380015 2084924809 384170736 1311014215 965001729 1188806821 552091284 1212839731 266649181 1798298047 2095814890 1156850168 1625443546 1263806696 41578247 1841534534 1847628671 689489995 1577211392 1031391476 1356402360 818586387 1173711655
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1097Value
def ProductNode1098 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 13
theorem ProductNode1098Value : ProductNode1098 = (word 1413352731 1304310541 1766003725 1526959730 0 0 0 0) := by
  unfold ProductNode1098
  have hp := ProductNode1092Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 12 = (word 333326677 2077800308 1895744101 1421280038 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 12 = (word 333326677 2077800308 1895744101 1421280038 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power _ _ _ 12 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 333326677 2077800308 1895744101 1421280038 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 1413352731 1304310541 1766003725 1526959730 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1098Value
def ProductNode1099 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 14
theorem ProductNode1099Value : ProductNode1099 = (word 249077099 118142344 831168597 184642489 0 0 0 0) := by
  unfold ProductNode1099
  have hp := ProductNode1098Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 13 = (word 1413352731 1304310541 1766003725 1526959730 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 13 = (word 1413352731 1304310541 1766003725 1526959730 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power _ _ _ 13 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1413352731 1304310541 1766003725 1526959730 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 249077099 118142344 831168597 184642489 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1099Value
def ProductNode1100 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 15
theorem ProductNode1100Value : ProductNode1100 = (word 1485075695 1712339281 958498434 2110349042 0 0 0 0) := by
  unfold ProductNode1100
  have hp := ProductNode1099Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 14 = (word 249077099 118142344 831168597 184642489 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 14 = (word 249077099 118142344 831168597 184642489 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power _ _ _ 14 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 249077099 118142344 831168597 184642489 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 1485075695 1712339281 958498434 2110349042 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1100Value
def ProductNode1101 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 16
theorem ProductNode1101Value : ProductNode1101 = (word 824457855 26943955 2131584268 779087766 0 0 0 0) := by
  unfold ProductNode1101
  have hp := ProductNode1100Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 15 = (word 1485075695 1712339281 958498434 2110349042 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 15 = (word 1485075695 1712339281 958498434 2110349042 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power _ _ _ 15 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1485075695 1712339281 958498434 2110349042 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 824457855 26943955 2131584268 779087766 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1101Value
def ProductNode1102 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 17
theorem ProductNode1102Value : ProductNode1102 = (word 897056690 1712444289 943403719 697033084 0 0 0 0) := by
  unfold ProductNode1102
  have hp := ProductNode1101Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 16 = (word 824457855 26943955 2131584268 779087766 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 16 = (word 824457855 26943955 2131584268 779087766 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power _ _ _ 16 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 824457855 26943955 2131584268 779087766 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 897056690 1712444289 943403719 697033084 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1102Value
def ProductNode1103 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 18
theorem ProductNode1103Value : ProductNode1103 = (word 1060321935 1363677754 1186255635 2037912145 0 0 0 0) := by
  unfold ProductNode1103
  have hp := ProductNode1102Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 17 = (word 897056690 1712444289 943403719 697033084 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 17 = (word 897056690 1712444289 943403719 697033084 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power _ _ _ 17 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 897056690 1712444289 943403719 697033084 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 1060321935 1363677754 1186255635 2037912145 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1103Value
def ProductNode1104 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 19
theorem ProductNode1104Value : ProductNode1104 = (word 520518199 1421739952 205899407 227545539 0 0 0 0) := by
  unfold ProductNode1104
  have hp := ProductNode1103Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 18 = (word 1060321935 1363677754 1186255635 2037912145 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 18 = (word 1060321935 1363677754 1186255635 2037912145 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power _ _ _ 18 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1060321935 1363677754 1186255635 2037912145 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 520518199 1421739952 205899407 227545539 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1104Value
def ProductNode1105 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 20
theorem ProductNode1105Value : ProductNode1105 = (word 1447956525 1196430366 403287518 642733444 0 0 0 0) := by
  unfold ProductNode1105
  have hp := ProductNode1104Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 19 = (word 520518199 1421739952 205899407 227545539 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 19 = (word 520518199 1421739952 205899407 227545539 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power _ _ _ 19 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 520518199 1421739952 205899407 227545539 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 1447956525 1196430366 403287518 642733444 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1105Value
def ProductNode1106 : WideExact := ProductNode1097 * ProductNode1105
theorem ProductNode1106Value : ProductNode1106 = (word 785349849 1475296862 56745443 2035534936 52263583 762781732 15968584 59385946) := by
  unfold ProductNode1106
  rw [ProductNode1097Value,ProductNode1105Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1841534534 1847628671 689489995 1577211392 1031391476 1356402360 818586387 1173711655 1447956525 1196430366 403287518 642733444 0 0 0 0 785349849 1475296862 56745443 2035534936 52263583 762781732 15968584 59385946
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1106Value
def ProductNode1107 : WideExact := ProductNode0011 * ProductNode1058
theorem ProductNode1107Value : ProductNode1107 = (word 279142710 2041898340 1121069870 1077953218 162927779 966799388 1315485273 221711159) := by
  unfold ProductNode1107
  rw [ProductNode0011Value,ProductNode1058Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 396628116 768192427 1939524855 207445053 0 0 0 0 2140108674 1580558896 1580183993 490142065 190663337 218425181 1734026848 1444475239 279142710 2041898340 1121069870 1077953218 162927779 966799388 1315485273 221711159
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1107Value
def ProductNode1108 : WideExact := ProductNode0012 * ProductNode1078
theorem ProductNode1108Value : ProductNode1108 = (word 124632573 437278023 958367101 782492690 252501360 809754955 961365832 95006686) := by
  unfold ProductNode1108
  rw [ProductNode0012Value,ProductNode1078Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1041011887 1924818691 1367256785 504967018 0 0 0 0 1908304466 1968595935 1678769165 1268118929 1844638953 1625731509 699805219 1912211543 124632573 437278023 958367101 782492690 252501360 809754955 961365832 95006686
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1108Value
def ProductNode1109 : WideExact := ProductNode0014 * ProductNode1096
theorem ProductNode1109Value : ProductNode1109 = (word 1598935921 234287772 2120465728 13836022 1078348236 301956070 637609659 1580876614) := by
  unfold ProductNode1109
  rw [ProductNode0014Value,ProductNode1096Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1267204270 787280122 1032572067 885576925 0 0 0 0 2136277780 1306596505 420003151 611762920 174490959 243405909 574186441 476385337 1598935921 234287772 2120465728 13836022 1078348236 301956070 637609659 1580876614
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1109Value
def ProductNode1110 : WideExact := ProductNode0015 * ProductNode1106
theorem ProductNode1110Value : ProductNode1110 = (word 1409129442 2084309601 589158405 1237253485 152642154 1366559479 675366623 28909601) := by
  unfold ProductNode1110
  rw [ProductNode0015Value,ProductNode1106Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2061769266 1818205438 1118312154 1003119532 0 0 0 0 785349849 1475296862 56745443 2035534936 52263583 762781732 15968584 59385946 1409129442 2084309601 589158405 1237253485 152642154 1366559479 675366623 28909601
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1110Value
def ProductNode1111 : WideExact := ProductNode1110 + (word 0 0 0 0 0 0 0 0)
theorem ProductNode1111Value : ProductNode1111 = (word 1409129442 2084309601 589158405 1237253485 152642154 1366559479 675366623 28909601) := by
  unfold ProductNode1111
  rw [ProductNode1110Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode1111Value
def ProductNode1112 : WideExact := ProductNode1109 + ProductNode1111
theorem ProductNode1112Value : ProductNode1112 = (word 860581716 171113726 562140486 1251089507 1230990390 1668515549 1312976282 1609786215) := by
  unfold ProductNode1112
  rw [ProductNode1109Value,ProductNode1111Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1598935921 234287772 2120465728 13836022 1078348236 301956070 637609659 1580876614 1 0 0 0 0 0 0 0 1409129442 2084309601 589158405 1237253485 152642154 1366559479 675366623 28909601 860581716 171113726 562140486 1251089507 1230990390 1668515549 1312976282 1609786215
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1112Value
def ProductNode1113 : WideExact := ProductNode1108 + ProductNode1112
theorem ProductNode1113Value : ProductNode1113 = (word 985214289 608391749 1520507587 2033582197 1483491750 330786857 126858467 1704792901) := by
  unfold ProductNode1113
  rw [ProductNode1108Value,ProductNode1112Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 124632573 437278023 958367101 782492690 252501360 809754955 961365832 95006686 1 0 0 0 0 0 0 0 860581716 171113726 562140486 1251089507 1230990390 1668515549 1312976282 1609786215 985214289 608391749 1520507587 2033582197 1483491750 330786857 126858467 1704792901
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1113Value
def ProductNode1114 : WideExact := ProductNode1107 + ProductNode1113
theorem ProductNode1114Value : ProductNode1114 = (word 1264356999 502806442 494093810 964051768 1646419529 1297586245 1442343740 1926504060) := by
  unfold ProductNode1114
  rw [ProductNode1107Value,ProductNode1113Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 279142710 2041898340 1121069870 1077953218 162927779 966799388 1315485273 221711159 1 0 0 0 0 0 0 0 985214289 608391749 1520507587 2033582197 1483491750 330786857 126858467 1704792901 1264356999 502806442 494093810 964051768 1646419529 1297586245 1442343740 1926504060
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1114Value
def ProductNode1115 : WideExact := (ProductParameter0) ^ 0
theorem ProductNode1115Value : ProductNode1115 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1115
  rw [show (ProductParameter0) = (word 1606372588 1964948915 1927659398 1846765263 0 0 0 0) from rfl]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1115Value
def ProductNode1116 : WideExact := (ProductParameter0) ^ 1
theorem ProductNode1116Value : ProductNode1116 = (word 1606372588 1964948915 1927659398 1846765263 0 0 0 0) := by
  unfold ProductNode1116
  have hp := ProductNode1115Value
  change (ProductParameter0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 1606372588 1964948915 1927659398 1846765263 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [show (ProductParameter0) = (word 1606372588 1964948915 1927659398 1846765263 0 0 0 0) from rfl]
  exact product_power _ _ _ 0 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1606372588 1964948915 1927659398 1846765263 0 0 0 0 1606372588 1964948915 1927659398 1846765263 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1116Value
def ProductNode1117 : WideExact := (ProductParameter0) ^ 2
theorem ProductNode1117Value : ProductNode1117 = (word 243140848 276123164 2118476880 1143024704 0 0 0 0) := by
  unfold ProductNode1117
  have hp := ProductNode1116Value
  change (ProductParameter0) ^ 1 = (word 1606372588 1964948915 1927659398 1846765263 0 0 0 0) at hp
  change (word 1606372588 1964948915 1927659398 1846765263 0 0 0 0) ^ 1 = (word 1606372588 1964948915 1927659398 1846765263 0 0 0 0) at hp
  rw [show (ProductParameter0) = (word 1606372588 1964948915 1927659398 1846765263 0 0 0 0) from rfl]
  exact product_power _ _ _ 1 hp (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 1606372588 1964948915 1927659398 1846765263 0 0 0 0 1606372588 1964948915 1927659398 1846765263 0 0 0 0 243140848 276123164 2118476880 1143024704 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1117Value
def ProductNode1118 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1117
theorem ProductNode1118Value : ProductNode1118 = (word 243140849 276123164 2118476880 1143024704 0 0 0 0) := by
  unfold ProductNode1118
  rw [ProductNode1117Value]
  exact product_add _ _ _ (by
    exact first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 243140848 276123164 2118476880 1143024704 0 0 0 0 243140849 276123164 2118476880 1143024704 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1118Value
def ProductNode1119 : WideExact := ProductNode1118⁻¹
theorem ProductNode1119Value : ProductNode1119 = (word 1654535945 1204994456 255726334 1636040365 0 0 0 0) := by
  unfold ProductNode1119
  rw [ProductNode1118Value]
  exact product_inverse _ _ (by
    exact product_mul _ _ _ (by
      exact first_muladd_remainders 0 0 0 0 0 0 0 0 243140849 276123164 2118476880 1143024704 0 0 0 0 1654535945 1204994456 255726334 1636040365 0 0 0 0 1 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1119Value
def ProductNode1120 : WideExact := (word 1 0 0 0 0 0 0 0) - ProductNode1117
theorem ProductNode1120Value : ProductNode1120 = (word 1904342800 1871360483 29006767 1004458943 0 0 0 0) := by
  unfold ProductNode1120
  rw [ProductNode1117Value]
  exact product_sub _ _ _ (by
    exact product_add _ _ _ (by
      exact first_muladd_remainders 1904342800 1871360483 29006767 1004458943 0 0 0 0 1 0 0 0 0 0 0 0 243140848 276123164 2118476880 1143024704 0 0 0 0 1 0 0 0 0 0 0 0
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)
        (by rfl)))
#print axioms ProductNode1120Value
def ProductNode1121 : WideExact := ProductNode1120 * ProductNode1119
theorem ProductNode1121Value : ProductNode1121 = (word 1161588242 262505265 511452668 1124597083 0 0 0 0) := by
  unfold ProductNode1121
  rw [ProductNode1120Value,ProductNode1119Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1904342800 1871360483 29006767 1004458943 0 0 0 0 1654535945 1204994456 255726334 1636040365 0 0 0 0 1161588242 262505265 511452668 1124597083 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1121Value
def ProductNode1122 : WideExact := (word 2 0 0 0 0 0 0 0) * (ProductParameter0)
theorem ProductNode1122Value : ProductNode1122 = (word 1065261529 1782414183 1707835149 1546046879 0 0 0 0) := by
  unfold ProductNode1122
  rw [show (ProductParameter0) = (word 1606372588 1964948915 1927659398 1846765263 0 0 0 0) from rfl]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1606372588 1964948915 1927659398 1846765263 0 0 0 0 1065261529 1782414183 1707835149 1546046879 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1122Value
def ProductNode1123 : WideExact := ProductNode1122 * ProductNode1119
theorem ProductNode1123Value : ProductNode1123 = (word 739848675 1789025050 731805655 1710543331 0 0 0 0) := by
  unfold ProductNode1123
  rw [ProductNode1122Value,ProductNode1119Value]
  exact product_mul _ _ _ (by
    exact first_muladd_remainders 0 0 0 0 0 0 0 0 1065261529 1782414183 1707835149 1546046879 0 0 0 0 1654535945 1204994456 255726334 1636040365 0 0 0 0 739848675 1789025050 731805655 1710543331 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl))
#print axioms ProductNode1123Value
def ProductNode1124 : WideExact := ProductNode1121 ^ 0
theorem ProductNode1124Value : ProductNode1124 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1124
  rw [ProductNode1121Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1124Value
end AspisRefine.PinnedArithmetic
