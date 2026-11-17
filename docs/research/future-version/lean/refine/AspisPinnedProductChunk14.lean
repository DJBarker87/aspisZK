import AspisPinnedProductChunk13
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1
def ProductNode1050 : WideExact := (TerminalChallenges ⟨23,by omega⟩) ^ 15
theorem ProductNode1050Value : ProductNode1050 = (word 851515388 673373894 1971131908 1533706278 0 0 0 0) := by
  unfold ProductNode1050
  have hp := ProductNode1049Value
  change (TerminalChallenges ⟨23,by omega⟩) ^ 14 = (word 798753110 1617249994 495668157 209435418 0 0 0 0) at hp
  change (word 1285111356 318736469 67293026 2127609548 0 0 0 0) ^ 14 = (word 798753110 1617249994 495668157 209435418 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨23,by omega⟩) = (word 1285111356 318736469 67293026 2127609548 0 0 0 0) from rfl]
  exact product_power (word 1285111356 318736469 67293026 2127609548 0 0 0 0) (word 798753110 1617249994 495668157 209435418 0 0 0 0) (word 851515388 673373894 1971131908 1533706278 0 0 0 0) 14 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 798753110 1617249994 495668157 209435418 0 0 0 0 1285111356 318736469 67293026 2127609548 0 0 0 0 851515388 673373894 1971131908 1533706278 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1050Value
def ProductNode1051 : WideExact := (TerminalChallenges ⟨23,by omega⟩) ^ 16
theorem ProductNode1051Value : ProductNode1051 = (word 1454069108 944562326 1570221920 1779357103 0 0 0 0) := by
  unfold ProductNode1051
  have hp := ProductNode1050Value
  change (TerminalChallenges ⟨23,by omega⟩) ^ 15 = (word 851515388 673373894 1971131908 1533706278 0 0 0 0) at hp
  change (word 1285111356 318736469 67293026 2127609548 0 0 0 0) ^ 15 = (word 851515388 673373894 1971131908 1533706278 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨23,by omega⟩) = (word 1285111356 318736469 67293026 2127609548 0 0 0 0) from rfl]
  exact product_power (word 1285111356 318736469 67293026 2127609548 0 0 0 0) (word 851515388 673373894 1971131908 1533706278 0 0 0 0) (word 1454069108 944562326 1570221920 1779357103 0 0 0 0) 15 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 851515388 673373894 1971131908 1533706278 0 0 0 0 1285111356 318736469 67293026 2127609548 0 0 0 0 1454069108 944562326 1570221920 1779357103 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1051Value
def ProductNode1052 : WideExact := ProductNode1047 * ProductNode1051
theorem ProductNode1052Value : ProductNode1052 = (word 958942882 1479509071 680081745 300870479 292284696 1492770849 1358988737 1433619066) := by
  unfold ProductNode1052
  rw [ProductNode1047Value,ProductNode1051Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 139321456 824666915 1087587621 1020477977 1164182770 1985835046 1048528952 1511366693 1454069108 944562326 1570221920 1779357103 0 0 0 0 958942882 1479509071 680081745 300870479 292284696 1492770849 1358988737 1433619066
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1052Value
def ProductNode1053 : WideExact := ProductNode0761 * (TerminalChallenges ⟨24,by omega⟩)
theorem ProductNode1053Value : ProductNode1053 = (word 163659946 927086793 1854795068 1773036119 2078485758 767578249 427969956 1032406029) := by
  unfold ProductNode1053
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  rw [ProductNode0761Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1334999239 990956020 1916508451 1378833822 678269772 363014294 1614212385 1347683965 1670970354 1832283886 2084695798 1122047282 0 0 0 0 163659946 927086793 1854795068 1773036119 2078485758 767578249 427969956 1032406029
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1053Value
def ProductNode1054 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1053
theorem ProductNode1054Value : ProductNode1054 = (word 163659947 927086793 1854795068 1773036119 2078485758 767578249 427969956 1032406029) := by
  unfold ProductNode1054
  rw [ProductNode1053Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 163659946 927086793 1854795068 1773036119 2078485758 767578249 427969956 1032406029 163659947 927086793 1854795068 1773036119 2078485758 767578249 427969956 1032406029
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1054Value
def ProductNode1055 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 0
theorem ProductNode1055Value : ProductNode1055 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1055
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1055Value
def ProductNode1056 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 1
theorem ProductNode1056Value : ProductNode1056 = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) := by
  unfold ProductNode1056
  have hp := ProductNode1055Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1056Value
def ProductNode1057 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 2
theorem ProductNode1057Value : ProductNode1057 = (word 2113373276 92169638 1087018390 1683348625 0 0 0 0) := by
  unfold ProductNode1057
  have hp := ProductNode1056Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 1 = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 1 = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) (word 2113373276 92169638 1087018390 1683348625 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 2113373276 92169638 1087018390 1683348625 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1057Value
def ProductNode1058 : WideExact := ProductNode0760 * ProductNode1057
theorem ProductNode1058Value : ProductNode1058 = (word 1771204547 983401994 1574859507 2089426236 534233669 434685430 1953430876 1944627168) := by
  unfold ProductNode1058
  rw [ProductNode0760Value,ProductNode1057Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1744674869 445774812 204632107 744441728 1542353363 357997795 565234927 253761519 2113373276 92169638 1087018390 1683348625 0 0 0 0 1771204547 983401994 1574859507 2089426236 534233669 434685430 1953430876 1944627168
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1058Value
def ProductNode1059 : WideExact := ProductNode1054 + ProductNode1058
theorem ProductNode1059Value : ProductNode1059 = (word 1934864494 1910488787 1282170928 1714978708 465235780 1202263679 233917185 829549550) := by
  unfold ProductNode1059
  rw [ProductNode1054Value,ProductNode1058Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 163659947 927086793 1854795068 1773036119 2078485758 767578249 427969956 1032406029 1 0 0 0 0 0 0 0 1771204547 983401994 1574859507 2089426236 534233669 434685430 1953430876 1944627168 1934864494 1910488787 1282170928 1714978708 465235780 1202263679 233917185 829549550
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1059Value
def ProductNode1060 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 3
theorem ProductNode1060Value : ProductNode1060 = (word 607012258 1618496757 1469745496 141715243 0 0 0 0) := by
  unfold ProductNode1060
  have hp := ProductNode1057Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 2 = (word 2113373276 92169638 1087018390 1683348625 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 2 = (word 2113373276 92169638 1087018390 1683348625 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) (word 2113373276 92169638 1087018390 1683348625 0 0 0 0) (word 607012258 1618496757 1469745496 141715243 0 0 0 0) 2 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2113373276 92169638 1087018390 1683348625 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 607012258 1618496757 1469745496 141715243 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1060Value
def ProductNode1061 : WideExact := (Opening0Point) * ProductNode1060
theorem ProductNode1061Value : ProductNode1061 = (word 563806672 1787031273 615077367 1969187883 483853786 510259590 226342805 1378815586) := by
  unfold ProductNode1061
  rw [show (Opening0Point) = (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) from rfl]
  rw [ProductNode1060Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953 607012258 1618496757 1469745496 141715243 0 0 0 0 563806672 1787031273 615077367 1969187883 483853786 510259590 226342805 1378815586
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1061Value
def ProductNode1062 : WideExact := ProductNode1059 + ProductNode1061
theorem ProductNode1062Value : ProductNode1062 = (word 351187519 1550036413 1897248295 1536682944 949089566 1712523269 460259990 60881489) := by
  unfold ProductNode1062
  rw [ProductNode1059Value,ProductNode1061Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1934864494 1910488787 1282170928 1714978708 465235780 1202263679 233917185 829549550 1 0 0 0 0 0 0 0 563806672 1787031273 615077367 1969187883 483853786 510259590 226342805 1378815586 351187519 1550036413 1897248295 1536682944 949089566 1712523269 460259990 60881489
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1062Value
def ProductNode1063 : WideExact := (AspisR1.RoundPairing.quarter) * ProductNode1062
theorem ProductNode1063Value : ProductNode1063 = (word 1698409615 924380015 2084924809 384170736 1311014215 965001729 1188806821 552091284) := by
  unfold ProductNode1063
  rw [QuarterValue,ProductNode1062Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 536870912 0 0 0 0 0 0 0 351187519 1550036413 1897248295 1536682944 949089566 1712523269 460259990 60881489 1698409615 924380015 2084924809 384170736 1311014215 965001729 1188806821 552091284
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1063Value
def ProductNode1064 : WideExact := (AspisR1.RoundPairing.quarter) * (Opening1Point)
theorem ProductNode1064Value : ProductNode1064 = (word 1021330282 68379914 1795030651 243400919 200250097 1949487028 2040020251 1034846173) := by
  unfold ProductNode1064
  rw [show (Opening1Point) = (word 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045) from rfl]
  rw [QuarterValue]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 536870912 0 0 0 0 0 0 0 1937837481 273519656 737671663 973603676 801000388 1355497171 1717630063 1991901045 1021330282 68379914 1795030651 243400919 200250097 1949487028 2040020251 1034846173
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1064Value
def ProductNode1065 : WideExact := ProductNode1063 * ProductNode1064
theorem ProductNode1065Value : ProductNode1065 = (word 949361584 489086864 998687420 967248450 1552354257 132960660 1488300129 478592477) := by
  unfold ProductNode1065
  rw [ProductNode1063Value,ProductNode1064Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1698409615 924380015 2084924809 384170736 1311014215 965001729 1188806821 552091284 1021330282 68379914 1795030651 243400919 200250097 1949487028 2040020251 1034846173 949361584 489086864 998687420 967248450 1552354257 132960660 1488300129 478592477
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1065Value
def ProductNode1066 : WideExact := ProductNode1052 + ProductNode1065
theorem ProductNode1066Value : ProductNode1066 = (word 1908304466 1968595935 1678769165 1268118929 1844638953 1625731509 699805219 1912211543) := by
  unfold ProductNode1066
  rw [ProductNode1052Value,ProductNode1065Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 958942882 1479509071 680081745 300870479 292284696 1492770849 1358988737 1433619066 1 0 0 0 0 0 0 0 949361584 489086864 998687420 967248450 1552354257 132960660 1488300129 478592477 1908304466 1968595935 1678769165 1268118929 1844638953 1625731509 699805219 1912211543
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1066Value
def ProductNode1067 : WideExact := ProductNode1026 * ProductNode1055
theorem ProductNode1067Value : ProductNode1067 = (word 536870912 0 0 0 0 0 0 0) := by
  unfold ProductNode1067
  rw [ProductNode1026Value,ProductNode1055Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_one_right _
#print axioms ProductNode1067Value
def ProductNode1068 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 4
theorem ProductNode1068Value : ProductNode1068 = (word 1141541708 1481617093 1847271460 711979483 0 0 0 0) := by
  unfold ProductNode1068
  have hp := ProductNode1060Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 3 = (word 607012258 1618496757 1469745496 141715243 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 3 = (word 607012258 1618496757 1469745496 141715243 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) (word 607012258 1618496757 1469745496 141715243 0 0 0 0) (word 1141541708 1481617093 1847271460 711979483 0 0 0 0) 3 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 607012258 1618496757 1469745496 141715243 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 1141541708 1481617093 1847271460 711979483 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1068Value
def ProductNode1069 : WideExact := ProductNode1028 * ProductNode1068
theorem ProductNode1069Value : ProductNode1069 = (word 675968819 266649181 1798298047 2095814890 1156850168 1625443546 1263806696 41578247) := by
  unfold ProductNode1069
  rw [ProductNode1028Value,ProductNode1068Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1062639603 164416191 1705910656 873683626 2100282076 1749354947 404148373 1618883831 1141541708 1481617093 1847271460 711979483 0 0 0 0 675968819 266649181 1798298047 2095814890 1156850168 1625443546 1263806696 41578247
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1069Value
def ProductNode1070 : WideExact := ProductNode1067 + ProductNode1069
theorem ProductNode1070Value : ProductNode1070 = (word 1212839731 266649181 1798298047 2095814890 1156850168 1625443546 1263806696 41578247) := by
  unfold ProductNode1070
  rw [ProductNode1067Value,ProductNode1069Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 536870912 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 675968819 266649181 1798298047 2095814890 1156850168 1625443546 1263806696 41578247 1212839731 266649181 1798298047 2095814890 1156850168 1625443546 1263806696 41578247
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1070Value
def ProductNode1071 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 5
theorem ProductNode1071Value : ProductNode1071 = (word 7312671 39958270 1402603606 775240108 0 0 0 0) := by
  unfold ProductNode1071
  have hp := ProductNode1068Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 4 = (word 1141541708 1481617093 1847271460 711979483 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 4 = (word 1141541708 1481617093 1847271460 711979483 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) (word 1141541708 1481617093 1847271460 711979483 0 0 0 0) (word 7312671 39958270 1402603606 775240108 0 0 0 0) 4 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1141541708 1481617093 1847271460 711979483 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 7312671 39958270 1402603606 775240108 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1071Value
def ProductNode1072 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 6
theorem ProductNode1072Value : ProductNode1072 = (word 1973959817 1546019938 1568607052 1116066156 0 0 0 0) := by
  unfold ProductNode1072
  have hp := ProductNode1071Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 5 = (word 7312671 39958270 1402603606 775240108 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 5 = (word 7312671 39958270 1402603606 775240108 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) (word 7312671 39958270 1402603606 775240108 0 0 0 0) (word 1973959817 1546019938 1568607052 1116066156 0 0 0 0) 5 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 7312671 39958270 1402603606 775240108 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 1973959817 1546019938 1568607052 1116066156 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1072Value
def ProductNode1073 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 7
theorem ProductNode1073Value : ProductNode1073 = (word 298325301 491721571 1795915356 264300532 0 0 0 0) := by
  unfold ProductNode1073
  have hp := ProductNode1072Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 6 = (word 1973959817 1546019938 1568607052 1116066156 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 6 = (word 1973959817 1546019938 1568607052 1116066156 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) (word 1973959817 1546019938 1568607052 1116066156 0 0 0 0) (word 298325301 491721571 1795915356 264300532 0 0 0 0) 6 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1973959817 1546019938 1568607052 1116066156 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 298325301 491721571 1795915356 264300532 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1073Value
def ProductNode1074 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 8
theorem ProductNode1074Value : ProductNode1074 = (word 1655112773 244120847 1612214716 820782239 0 0 0 0) := by
  unfold ProductNode1074
  have hp := ProductNode1073Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 7 = (word 298325301 491721571 1795915356 264300532 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 7 = (word 298325301 491721571 1795915356 264300532 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) (word 298325301 491721571 1795915356 264300532 0 0 0 0) (word 1655112773 244120847 1612214716 820782239 0 0 0 0) 7 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 298325301 491721571 1795915356 264300532 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 1655112773 244120847 1612214716 820782239 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1074Value
def ProductNode1075 : WideExact := ProductNode1032 * ProductNode1074
theorem ProductNode1075Value : ProductNode1075 = (word 112068568 2086676398 1186947990 1745162191 2078128180 572740917 1166961266 691588633) := by
  unfold ProductNode1075
  rw [ProductNode1032Value,ProductNode1074Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 875627239 1873706419 467461342 73732486 1724121208 1628532301 1162122336 1316826440 1655112773 244120847 1612214716 820782239 0 0 0 0 112068568 2086676398 1186947990 1745162191 2078128180 572740917 1166961266 691588633
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1075Value
def ProductNode1076 : WideExact := ProductNode1070 + ProductNode1075
theorem ProductNode1076Value : ProductNode1076 = (word 1324908299 205841932 837762390 1693493434 1087494701 50700816 283284315 733166880) := by
  unfold ProductNode1076
  rw [ProductNode1070Value,ProductNode1075Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1212839731 266649181 1798298047 2095814890 1156850168 1625443546 1263806696 41578247 1 0 0 0 0 0 0 0 112068568 2086676398 1186947990 1745162191 2078128180 572740917 1166961266 691588633 1324908299 205841932 837762390 1693493434 1087494701 50700816 283284315 733166880
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1076Value
def ProductNode1077 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 9
theorem ProductNode1077Value : ProductNode1077 = (word 2108237768 1057345728 119620508 867245183 0 0 0 0) := by
  unfold ProductNode1077
  have hp := ProductNode1074Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 8 = (word 1655112773 244120847 1612214716 820782239 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 8 = (word 1655112773 244120847 1612214716 820782239 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) (word 1655112773 244120847 1612214716 820782239 0 0 0 0) (word 2108237768 1057345728 119620508 867245183 0 0 0 0) 8 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1655112773 244120847 1612214716 820782239 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 2108237768 1057345728 119620508 867245183 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1077Value
def ProductNode1078 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 10
theorem ProductNode1078Value : ProductNode1078 = (word 1621585427 1136472922 41462494 1061816075 0 0 0 0) := by
  unfold ProductNode1078
  have hp := ProductNode1077Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 9 = (word 2108237768 1057345728 119620508 867245183 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 9 = (word 2108237768 1057345728 119620508 867245183 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) (word 2108237768 1057345728 119620508 867245183 0 0 0 0) (word 1621585427 1136472922 41462494 1061816075 0 0 0 0) 9 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2108237768 1057345728 119620508 867245183 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 1621585427 1136472922 41462494 1061816075 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1078Value
def ProductNode1079 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 11
theorem ProductNode1079Value : ProductNode1079 = (word 1587736277 1936011317 1113691231 390787284 0 0 0 0) := by
  unfold ProductNode1079
  have hp := ProductNode1078Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 10 = (word 1621585427 1136472922 41462494 1061816075 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 10 = (word 1621585427 1136472922 41462494 1061816075 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) (word 1621585427 1136472922 41462494 1061816075 0 0 0 0) (word 1587736277 1936011317 1113691231 390787284 0 0 0 0) 10 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1621585427 1136472922 41462494 1061816075 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 1587736277 1936011317 1113691231 390787284 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1079Value
def ProductNode1080 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 12
theorem ProductNode1080Value : ProductNode1080 = (word 333326677 2077800308 1895744101 1421280038 0 0 0 0) := by
  unfold ProductNode1080
  have hp := ProductNode1079Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 11 = (word 1587736277 1936011317 1113691231 390787284 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 11 = (word 1587736277 1936011317 1113691231 390787284 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) (word 1587736277 1936011317 1113691231 390787284 0 0 0 0) (word 333326677 2077800308 1895744101 1421280038 0 0 0 0) 11 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1587736277 1936011317 1113691231 390787284 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 333326677 2077800308 1895744101 1421280038 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1080Value
def ProductNode1081 : WideExact := ProductNode1039 * ProductNode1080
theorem ProductNode1081Value : ProductNode1081 = (word 530990867 1962450941 419081970 1445962249 1395118420 975821508 788121885 2026895136) := by
  unfold ProductNode1081
  rw [ProductNode1039Value,ProductNode1080Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1021330282 68379914 1795030651 243400919 200250097 1949487028 2040020251 1034846173 333326677 2077800308 1895744101 1421280038 0 0 0 0 530990867 1962450941 419081970 1445962249 1395118420 975821508 788121885 2026895136
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1081Value
def ProductNode1082 : WideExact := ProductNode1076 + ProductNode1081
theorem ProductNode1082Value : ProductNode1082 = (word 1855899166 20809226 1256844360 991972036 335129474 1026522324 1071406200 612578369) := by
  unfold ProductNode1082
  rw [ProductNode1076Value,ProductNode1081Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1324908299 205841932 837762390 1693493434 1087494701 50700816 283284315 733166880 1 0 0 0 0 0 0 0 530990867 1962450941 419081970 1445962249 1395118420 975821508 788121885 2026895136 1855899166 20809226 1256844360 991972036 335129474 1026522324 1071406200 612578369
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1082Value
def ProductNode1083 : WideExact := ProductNode1063 * ProductNode1082
theorem ProductNode1083Value : ProductNode1083 = (word 317080011 312172349 442682002 1782875272 1349936187 1976593080 1256276493 1336330258) := by
  unfold ProductNode1083
  rw [ProductNode1063Value,ProductNode1082Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1698409615 924380015 2084924809 384170736 1311014215 965001729 1188806821 552091284 1855899166 20809226 1256844360 991972036 335129474 1026522324 1071406200 612578369 317080011 312172349 442682002 1782875272 1349936187 1976593080 1256276493 1336330258
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1083Value
def ProductNode1084 : WideExact := ProductNode1083 * ProductNode1068
theorem ProductNode1084Value : ProductNode1084 = (word 2136277780 1306596505 420003151 611762920 174490959 243405909 574186441 476385337) := by
  unfold ProductNode1084
  rw [ProductNode1083Value,ProductNode1068Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 317080011 312172349 442682002 1782875272 1349936187 1976593080 1256276493 1336330258 1141541708 1481617093 1847271460 711979483 0 0 0 0 2136277780 1306596505 420003151 611762920 174490959 243405909 574186441 476385337
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1084Value
def ProductNode1085 : WideExact := ProductNode1063 * ProductNode1070
theorem ProductNode1085Value : ProductNode1085 = (word 1841534534 1847628671 689489995 1577211392 1031391476 1356402360 818586387 1173711655) := by
  unfold ProductNode1085
  rw [ProductNode1063Value,ProductNode1070Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1698409615 924380015 2084924809 384170736 1311014215 965001729 1188806821 552091284 1212839731 266649181 1798298047 2095814890 1156850168 1625443546 1263806696 41578247 1841534534 1847628671 689489995 1577211392 1031391476 1356402360 818586387 1173711655
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1085Value
def ProductNode1086 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 13
theorem ProductNode1086Value : ProductNode1086 = (word 1413352731 1304310541 1766003725 1526959730 0 0 0 0) := by
  unfold ProductNode1086
  have hp := ProductNode1080Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 12 = (word 333326677 2077800308 1895744101 1421280038 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 12 = (word 333326677 2077800308 1895744101 1421280038 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) (word 333326677 2077800308 1895744101 1421280038 0 0 0 0) (word 1413352731 1304310541 1766003725 1526959730 0 0 0 0) 12 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 333326677 2077800308 1895744101 1421280038 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 1413352731 1304310541 1766003725 1526959730 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1086Value
def ProductNode1087 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 14
theorem ProductNode1087Value : ProductNode1087 = (word 249077099 118142344 831168597 184642489 0 0 0 0) := by
  unfold ProductNode1087
  have hp := ProductNode1086Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 13 = (word 1413352731 1304310541 1766003725 1526959730 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 13 = (word 1413352731 1304310541 1766003725 1526959730 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) (word 1413352731 1304310541 1766003725 1526959730 0 0 0 0) (word 249077099 118142344 831168597 184642489 0 0 0 0) 13 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1413352731 1304310541 1766003725 1526959730 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 249077099 118142344 831168597 184642489 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1087Value
def ProductNode1088 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 15
theorem ProductNode1088Value : ProductNode1088 = (word 1485075695 1712339281 958498434 2110349042 0 0 0 0) := by
  unfold ProductNode1088
  have hp := ProductNode1087Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 14 = (word 249077099 118142344 831168597 184642489 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 14 = (word 249077099 118142344 831168597 184642489 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) (word 249077099 118142344 831168597 184642489 0 0 0 0) (word 1485075695 1712339281 958498434 2110349042 0 0 0 0) 14 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 249077099 118142344 831168597 184642489 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 1485075695 1712339281 958498434 2110349042 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1088Value
def ProductNode1089 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 16
theorem ProductNode1089Value : ProductNode1089 = (word 824457855 26943955 2131584268 779087766 0 0 0 0) := by
  unfold ProductNode1089
  have hp := ProductNode1088Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 15 = (word 1485075695 1712339281 958498434 2110349042 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 15 = (word 1485075695 1712339281 958498434 2110349042 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) (word 1485075695 1712339281 958498434 2110349042 0 0 0 0) (word 824457855 26943955 2131584268 779087766 0 0 0 0) 15 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1485075695 1712339281 958498434 2110349042 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 824457855 26943955 2131584268 779087766 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1089Value
def ProductNode1090 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 17
theorem ProductNode1090Value : ProductNode1090 = (word 897056690 1712444289 943403719 697033084 0 0 0 0) := by
  unfold ProductNode1090
  have hp := ProductNode1089Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 16 = (word 824457855 26943955 2131584268 779087766 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 16 = (word 824457855 26943955 2131584268 779087766 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) (word 824457855 26943955 2131584268 779087766 0 0 0 0) (word 897056690 1712444289 943403719 697033084 0 0 0 0) 16 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 824457855 26943955 2131584268 779087766 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 897056690 1712444289 943403719 697033084 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1090Value
def ProductNode1091 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 18
theorem ProductNode1091Value : ProductNode1091 = (word 1060321935 1363677754 1186255635 2037912145 0 0 0 0) := by
  unfold ProductNode1091
  have hp := ProductNode1090Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 17 = (word 897056690 1712444289 943403719 697033084 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 17 = (word 897056690 1712444289 943403719 697033084 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) (word 897056690 1712444289 943403719 697033084 0 0 0 0) (word 1060321935 1363677754 1186255635 2037912145 0 0 0 0) 17 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 897056690 1712444289 943403719 697033084 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 1060321935 1363677754 1186255635 2037912145 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1091Value
def ProductNode1092 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 19
theorem ProductNode1092Value : ProductNode1092 = (word 520518199 1421739952 205899407 227545539 0 0 0 0) := by
  unfold ProductNode1092
  have hp := ProductNode1091Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 18 = (word 1060321935 1363677754 1186255635 2037912145 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 18 = (word 1060321935 1363677754 1186255635 2037912145 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) (word 1060321935 1363677754 1186255635 2037912145 0 0 0 0) (word 520518199 1421739952 205899407 227545539 0 0 0 0) 18 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1060321935 1363677754 1186255635 2037912145 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 520518199 1421739952 205899407 227545539 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1092Value
def ProductNode1093 : WideExact := (TerminalChallenges ⟨24,by omega⟩) ^ 20
theorem ProductNode1093Value : ProductNode1093 = (word 1447956525 1196430366 403287518 642733444 0 0 0 0) := by
  unfold ProductNode1093
  have hp := ProductNode1092Value
  change (TerminalChallenges ⟨24,by omega⟩) ^ 19 = (word 520518199 1421739952 205899407 227545539 0 0 0 0) at hp
  change (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) ^ 19 = (word 520518199 1421739952 205899407 227545539 0 0 0 0) at hp
  rw [show (TerminalChallenges ⟨24,by omega⟩) = (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) from rfl]
  exact product_power (word 1670970354 1832283886 2084695798 1122047282 0 0 0 0) (word 520518199 1421739952 205899407 227545539 0 0 0 0) (word 1447956525 1196430366 403287518 642733444 0 0 0 0) 19 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 520518199 1421739952 205899407 227545539 0 0 0 0 1670970354 1832283886 2084695798 1122047282 0 0 0 0 1447956525 1196430366 403287518 642733444 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1093Value
def ProductNode1094 : WideExact := ProductNode1085 * ProductNode1093
theorem ProductNode1094Value : ProductNode1094 = (word 785349849 1475296862 56745443 2035534936 52263583 762781732 15968584 59385946) := by
  unfold ProductNode1094
  rw [ProductNode1085Value,ProductNode1093Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1841534534 1847628671 689489995 1577211392 1031391476 1356402360 818586387 1173711655 1447956525 1196430366 403287518 642733444 0 0 0 0 785349849 1475296862 56745443 2035534936 52263583 762781732 15968584 59385946
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1094Value
def ProductNode1095 : WideExact := ProductNode0011 * ProductNode1046
theorem ProductNode1095Value : ProductNode1095 = (word 279142710 2041898340 1121069870 1077953218 162927779 966799388 1315485273 221711159) := by
  unfold ProductNode1095
  rw [ProductNode0011Value,ProductNode1046Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 396628116 768192427 1939524855 207445053 0 0 0 0 2140108674 1580558896 1580183993 490142065 190663337 218425181 1734026848 1444475239 279142710 2041898340 1121069870 1077953218 162927779 966799388 1315485273 221711159
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1095Value
def ProductNode1096 : WideExact := ProductNode0012 * ProductNode1066
theorem ProductNode1096Value : ProductNode1096 = (word 124632573 437278023 958367101 782492690 252501360 809754955 961365832 95006686) := by
  unfold ProductNode1096
  rw [ProductNode0012Value,ProductNode1066Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1041011887 1924818691 1367256785 504967018 0 0 0 0 1908304466 1968595935 1678769165 1268118929 1844638953 1625731509 699805219 1912211543 124632573 437278023 958367101 782492690 252501360 809754955 961365832 95006686
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1096Value
def ProductNode1097 : WideExact := ProductNode0014 * ProductNode1084
theorem ProductNode1097Value : ProductNode1097 = (word 1598935921 234287772 2120465728 13836022 1078348236 301956070 637609659 1580876614) := by
  unfold ProductNode1097
  rw [ProductNode0014Value,ProductNode1084Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1267204270 787280122 1032572067 885576925 0 0 0 0 2136277780 1306596505 420003151 611762920 174490959 243405909 574186441 476385337 1598935921 234287772 2120465728 13836022 1078348236 301956070 637609659 1580876614
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1097Value
def ProductNode1098 : WideExact := ProductNode0015 * ProductNode1094
theorem ProductNode1098Value : ProductNode1098 = (word 1409129442 2084309601 589158405 1237253485 152642154 1366559479 675366623 28909601) := by
  unfold ProductNode1098
  rw [ProductNode0015Value,ProductNode1094Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2061769266 1818205438 1118312154 1003119532 0 0 0 0 785349849 1475296862 56745443 2035534936 52263583 762781732 15968584 59385946 1409129442 2084309601 589158405 1237253485 152642154 1366559479 675366623 28909601
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1098Value
def ProductNode1099 : WideExact := ProductNode1098 + (word 0 0 0 0 0 0 0 0)
theorem ProductNode1099Value : ProductNode1099 = (word 1409129442 2084309601 589158405 1237253485 152642154 1366559479 675366623 28909601) := by
  unfold ProductNode1099
  rw [ProductNode1098Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode1099Value
def ProductNode1100 : WideExact := ProductNode1097 + ProductNode1099
theorem ProductNode1100Value : ProductNode1100 = (word 860581716 171113726 562140486 1251089507 1230990390 1668515549 1312976282 1609786215) := by
  unfold ProductNode1100
  rw [ProductNode1097Value,ProductNode1099Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1598935921 234287772 2120465728 13836022 1078348236 301956070 637609659 1580876614 1 0 0 0 0 0 0 0 1409129442 2084309601 589158405 1237253485 152642154 1366559479 675366623 28909601 860581716 171113726 562140486 1251089507 1230990390 1668515549 1312976282 1609786215
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1100Value
def ProductNode1101 : WideExact := ProductNode1096 + ProductNode1100
theorem ProductNode1101Value : ProductNode1101 = (word 985214289 608391749 1520507587 2033582197 1483491750 330786857 126858467 1704792901) := by
  unfold ProductNode1101
  rw [ProductNode1096Value,ProductNode1100Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 124632573 437278023 958367101 782492690 252501360 809754955 961365832 95006686 1 0 0 0 0 0 0 0 860581716 171113726 562140486 1251089507 1230990390 1668515549 1312976282 1609786215 985214289 608391749 1520507587 2033582197 1483491750 330786857 126858467 1704792901
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1101Value
def ProductNode1102 : WideExact := ProductNode1095 + ProductNode1101
theorem ProductNode1102Value : ProductNode1102 = (word 1264356999 502806442 494093810 964051768 1646419529 1297586245 1442343740 1926504060) := by
  unfold ProductNode1102
  rw [ProductNode1095Value,ProductNode1101Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 279142710 2041898340 1121069870 1077953218 162927779 966799388 1315485273 221711159 1 0 0 0 0 0 0 0 985214289 608391749 1520507587 2033582197 1483491750 330786857 126858467 1704792901 1264356999 502806442 494093810 964051768 1646419529 1297586245 1442343740 1926504060
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1102Value
def ProductNode1103 : WideExact := (ProductParameter0) ^ 0
theorem ProductNode1103Value : ProductNode1103 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1103
  rw [show (ProductParameter0) = (word 1606372588 1964948915 1927659398 1846765263 0 0 0 0) from rfl]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1103Value
def ProductNode1104 : WideExact := (ProductParameter0) ^ 1
theorem ProductNode1104Value : ProductNode1104 = (word 1606372588 1964948915 1927659398 1846765263 0 0 0 0) := by
  unfold ProductNode1104
  have hp := ProductNode1103Value
  change (ProductParameter0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  change (word 1606372588 1964948915 1927659398 1846765263 0 0 0 0) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [show (ProductParameter0) = (word 1606372588 1964948915 1927659398 1846765263 0 0 0 0) from rfl]
  exact product_power (word 1606372588 1964948915 1927659398 1846765263 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1606372588 1964948915 1927659398 1846765263 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1606372588 1964948915 1927659398 1846765263 0 0 0 0 1606372588 1964948915 1927659398 1846765263 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1104Value
def ProductNode1105 : WideExact := (ProductParameter0) ^ 2
theorem ProductNode1105Value : ProductNode1105 = (word 243140848 276123164 2118476880 1143024704 0 0 0 0) := by
  unfold ProductNode1105
  have hp := ProductNode1104Value
  change (ProductParameter0) ^ 1 = (word 1606372588 1964948915 1927659398 1846765263 0 0 0 0) at hp
  change (word 1606372588 1964948915 1927659398 1846765263 0 0 0 0) ^ 1 = (word 1606372588 1964948915 1927659398 1846765263 0 0 0 0) at hp
  rw [show (ProductParameter0) = (word 1606372588 1964948915 1927659398 1846765263 0 0 0 0) from rfl]
  exact product_power (word 1606372588 1964948915 1927659398 1846765263 0 0 0 0) (word 1606372588 1964948915 1927659398 1846765263 0 0 0 0) (word 243140848 276123164 2118476880 1143024704 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1606372588 1964948915 1927659398 1846765263 0 0 0 0 1606372588 1964948915 1927659398 1846765263 0 0 0 0 243140848 276123164 2118476880 1143024704 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1105Value
def ProductNode1106 : WideExact := (word 1 0 0 0 0 0 0 0) + ProductNode1105
theorem ProductNode1106Value : ProductNode1106 = (word 243140849 276123164 2118476880 1143024704 0 0 0 0) := by
  unfold ProductNode1106
  rw [ProductNode1105Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 243140848 276123164 2118476880 1143024704 0 0 0 0 243140849 276123164 2118476880 1143024704 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1106Value
def ProductNode1107 : WideExact := ProductNode1106⁻¹
theorem ProductNode1107Value : ProductNode1107 = (word 1654535945 1204994456 255726334 1636040365 0 0 0 0) := by
  unfold ProductNode1107
  rw [ProductNode1106Value]
  exact product_inverse (word 243140849 276123164 2118476880 1143024704 0 0 0 0) (word 1654535945 1204994456 255726334 1636040365 0 0 0 0) (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add,show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl] using (first_muladd_remainders 0 0 0 0 0 0 0 0 243140849 276123164 2118476880 1143024704 0 0 0 0 1654535945 1204994456 255726334 1636040365 0 0 0 0 1 0 0 0 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1107Value
def ProductNode1108 : WideExact := (word 1 0 0 0 0 0 0 0) - ProductNode1105
theorem ProductNode1108Value : ProductNode1108 = (word 1904342800 1871360483 29006767 1004458943 0 0 0 0) := by
  unfold ProductNode1108
  rw [ProductNode1105Value]
  exact product_sub (word 1 0 0 0 0 0 0 0) (word 243140848 276123164 2118476880 1143024704 0 0 0 0) (word 1904342800 1871360483 29006767 1004458943 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1904342800 1871360483 29006767 1004458943 0 0 0 0 1 0 0 0 0 0 0 0 243140848 276123164 2118476880 1143024704 0 0 0 0 1 0 0 0 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1108Value
def ProductNode1109 : WideExact := ProductNode1108 * ProductNode1107
theorem ProductNode1109Value : ProductNode1109 = (word 1161588242 262505265 511452668 1124597083 0 0 0 0) := by
  unfold ProductNode1109
  rw [ProductNode1108Value,ProductNode1107Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1904342800 1871360483 29006767 1004458943 0 0 0 0 1654535945 1204994456 255726334 1636040365 0 0 0 0 1161588242 262505265 511452668 1124597083 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1109Value
def ProductNode1110 : WideExact := (word 2 0 0 0 0 0 0 0) * (ProductParameter0)
theorem ProductNode1110Value : ProductNode1110 = (word 1065261529 1782414183 1707835149 1546046879 0 0 0 0) := by
  unfold ProductNode1110
  rw [show (ProductParameter0) = (word 1606372588 1964948915 1927659398 1846765263 0 0 0 0) from rfl]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1606372588 1964948915 1927659398 1846765263 0 0 0 0 1065261529 1782414183 1707835149 1546046879 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1110Value
def ProductNode1111 : WideExact := ProductNode1110 * ProductNode1107
theorem ProductNode1111Value : ProductNode1111 = (word 739848675 1789025050 731805655 1710543331 0 0 0 0) := by
  unfold ProductNode1111
  rw [ProductNode1110Value,ProductNode1107Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1065261529 1782414183 1707835149 1546046879 0 0 0 0 1654535945 1204994456 255726334 1636040365 0 0 0 0 739848675 1789025050 731805655 1710543331 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1111Value
def ProductNode1112 : WideExact := ProductNode1109 ^ 0
theorem ProductNode1112Value : ProductNode1112 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1112
  rw [ProductNode1109Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1112Value
def ProductNode1113 : WideExact := ProductNode1109 ^ 1
theorem ProductNode1113Value : ProductNode1113 = (word 1161588242 262505265 511452668 1124597083 0 0 0 0) := by
  unfold ProductNode1113
  have hp := ProductNode1112Value
  change (ProductNode1109) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1109Value] at hp
  rw [ProductNode1109Value]
  exact product_power (word 1161588242 262505265 511452668 1124597083 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1161588242 262505265 511452668 1124597083 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1161588242 262505265 511452668 1124597083 0 0 0 0 1161588242 262505265 511452668 1124597083 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1113Value
def ProductNode1114 : WideExact := ProductNode1109 ^ 2
theorem ProductNode1114Value : ProductNode1114 = (word 1917012362 238527225 422129917 616046247 0 0 0 0) := by
  unfold ProductNode1114
  have hp := ProductNode1113Value
  change (ProductNode1109) ^ 1 = (word 1161588242 262505265 511452668 1124597083 0 0 0 0) at hp
  rw [ProductNode1109Value] at hp
  rw [ProductNode1109Value]
  exact product_power (word 1161588242 262505265 511452668 1124597083 0 0 0 0) (word 1161588242 262505265 511452668 1124597083 0 0 0 0) (word 1917012362 238527225 422129917 616046247 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1161588242 262505265 511452668 1124597083 0 0 0 0 1161588242 262505265 511452668 1124597083 0 0 0 0 1917012362 238527225 422129917 616046247 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1114Value
def ProductNode1115 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1114
theorem ProductNode1115Value : ProductNode1115 = (word 1686541077 477054450 844259834 1232092494 0 0 0 0) := by
  unfold ProductNode1115
  rw [ProductNode1114Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 1917012362 238527225 422129917 616046247 0 0 0 0 1686541077 477054450 844259834 1232092494 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1115Value
def ProductNode1116 : WideExact := ProductNode1115 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1116Value : ProductNode1116 = (word 1686541076 477054450 844259834 1232092494 0 0 0 0) := by
  unfold ProductNode1116
  rw [ProductNode1115Value]
  exact product_sub (word 1686541077 477054450 844259834 1232092494 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1686541076 477054450 844259834 1232092494 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1686541076 477054450 844259834 1232092494 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1686541077 477054450 844259834 1232092494 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1116Value
def ProductNode1117 : WideExact := ProductNode1116 ^ 0
theorem ProductNode1117Value : ProductNode1117 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1117
  rw [ProductNode1116Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1117Value
def ProductNode1118 : WideExact := ProductNode1116 ^ 1
theorem ProductNode1118Value : ProductNode1118 = (word 1686541076 477054450 844259834 1232092494 0 0 0 0) := by
  unfold ProductNode1118
  have hp := ProductNode1117Value
  change (ProductNode1116) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1116Value] at hp
  rw [ProductNode1116Value]
  exact product_power (word 1686541076 477054450 844259834 1232092494 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1686541076 477054450 844259834 1232092494 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1686541076 477054450 844259834 1232092494 0 0 0 0 1686541076 477054450 844259834 1232092494 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1118Value
def ProductNode1119 : WideExact := ProductNode1116 ^ 2
theorem ProductNode1119Value : ProductNode1119 = (word 779415419 1759375351 1990342417 984382758 0 0 0 0) := by
  unfold ProductNode1119
  have hp := ProductNode1118Value
  change (ProductNode1116) ^ 1 = (word 1686541076 477054450 844259834 1232092494 0 0 0 0) at hp
  rw [ProductNode1116Value] at hp
  rw [ProductNode1116Value]
  exact product_power (word 1686541076 477054450 844259834 1232092494 0 0 0 0) (word 1686541076 477054450 844259834 1232092494 0 0 0 0) (word 779415419 1759375351 1990342417 984382758 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1686541076 477054450 844259834 1232092494 0 0 0 0 1686541076 477054450 844259834 1232092494 0 0 0 0 779415419 1759375351 1990342417 984382758 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1119Value
def ProductNode1120 : WideExact := (word 2 0 0 0 0 0 0 0) * ProductNode1119
theorem ProductNode1120Value : ProductNode1120 = (word 1558830838 1371267055 1833201187 1968765516 0 0 0 0) := by
  unfold ProductNode1120
  rw [ProductNode1119Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 2 0 0 0 0 0 0 0 779415419 1759375351 1990342417 984382758 0 0 0 0 1558830838 1371267055 1833201187 1968765516 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode1120Value
def ProductNode1121 : WideExact := ProductNode1120 - (word 1 0 0 0 0 0 0 0)
theorem ProductNode1121Value : ProductNode1121 = (word 1558830837 1371267055 1833201187 1968765516 0 0 0 0) := by
  unfold ProductNode1121
  rw [ProductNode1120Value]
  exact product_sub (word 1558830838 1371267055 1833201187 1968765516 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1558830837 1371267055 1833201187 1968765516 0 0 0 0) (by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1558830837 1371267055 1833201187 1968765516 0 0 0 0 1 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1558830838 1371267055 1833201187 1968765516 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)))
#print axioms ProductNode1121Value
def ProductNode1122 : WideExact := ProductNode1121 ^ 0
theorem ProductNode1122Value : ProductNode1122 = (word 1 0 0 0 0 0 0 0) := by
  unfold ProductNode1122
  rw [ProductNode1121Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact pow_zero _
#print axioms ProductNode1122Value
def ProductNode1123 : WideExact := ProductNode1121 ^ 1
theorem ProductNode1123Value : ProductNode1123 = (word 1558830837 1371267055 1833201187 1968765516 0 0 0 0) := by
  unfold ProductNode1123
  have hp := ProductNode1122Value
  change (ProductNode1121) ^ 0 = (word 1 0 0 0 0 0 0 0) at hp
  rw [ProductNode1121Value] at hp
  rw [ProductNode1121Value]
  exact product_power (word 1558830837 1371267055 1833201187 1968765516 0 0 0 0) (word 1 0 0 0 0 0 0 0) (word 1558830837 1371267055 1833201187 1968765516 0 0 0 0) 0 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 1558830837 1371267055 1833201187 1968765516 0 0 0 0 1558830837 1371267055 1833201187 1968765516 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1123Value
def ProductNode1124 : WideExact := ProductNode1121 ^ 2
theorem ProductNode1124Value : ProductNode1124 = (word 1973192790 649380903 490623445 762551047 0 0 0 0) := by
  unfold ProductNode1124
  have hp := ProductNode1123Value
  change (ProductNode1121) ^ 1 = (word 1558830837 1371267055 1833201187 1968765516 0 0 0 0) at hp
  rw [ProductNode1121Value] at hp
  rw [ProductNode1121Value]
  exact product_power (word 1558830837 1371267055 1833201187 1968765516 0 0 0 0) (word 1558830837 1371267055 1833201187 1968765516 0 0 0 0) (word 1973192790 649380903 490623445 762551047 0 0 0 0) 1 hp (by
    exact by
      simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1558830837 1371267055 1833201187 1968765516 0 0 0 0 1558830837 1371267055 1833201187 1968765516 0 0 0 0 1973192790 649380903 490623445 762551047 0 0 0 0
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)
      (by rfl)))
#print axioms ProductNode1124Value
end AspisRefine.PinnedArithmetic
