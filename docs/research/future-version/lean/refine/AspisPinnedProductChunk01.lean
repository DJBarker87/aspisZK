import AspisPinnedProductChunk00
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1
def ProductNode0075 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode0073
theorem ProductNode0075Value : ProductNode0075 = (word 101583468 892545990 1174174279 810906549 0 0 0 0) := by
  unfold ProductNode0075
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode0073Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 1765630026 1610859471 268488970 866249931 0 0 0 0 101583468 892545990 1174174279 810906549 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0075Value
def ProductNode0076 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode0072
theorem ProductNode0076Value : ProductNode0076 = (word 2044482022 119489987 545977859 1420366999 0 0 0 0) := by
  unfold ProductNode0076
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode0072Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 1662628401 1730349458 814466829 139133283 0 0 0 0 2044482022 119489987 545977859 1420366999 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0076Value
def ProductNode0077 : WideExact := ProductNode0000 * ProductNode0076
theorem ProductNode0077Value : ProductNode0077 = (word 1784430424 304498238 334392706 1606020984 0 0 0 0) := by
  unfold ProductNode0077
  rw [ProductNode0000Value,ProductNode0076Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 284789395 150315425 1048048218 1349337991 0 0 0 0 2044482022 119489987 545977859 1420366999 0 0 0 0 1784430424 304498238 334392706 1606020984 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0077Value
def ProductNode0078 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode0076
theorem ProductNode0078Value : ProductNode0078 = (word 260051598 1962475396 211585153 1961829662 0 0 0 0) := by
  unfold ProductNode0078
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode0076Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 2044482022 119489987 545977859 1420366999 0 0 0 0 260051598 1962475396 211585153 1961829662 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0078Value
def ProductNode0079 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode0071
theorem ProductNode0079Value : ProductNode0079 = (word 95850780 1438000786 729476296 138248381 0 0 0 0) := by
  unfold ProductNode0079
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode0071Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 1758479181 1020866597 1543943125 277381664 0 0 0 0 95850780 1438000786 729476296 138248381 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0079Value
def ProductNode0080 : WideExact := ProductNode0001 * ProductNode0079
theorem ProductNode0080Value : ProductNode0080 = (word 1011019457 1236872637 456816435 1776033700 0 0 0 0) := by
  unfold ProductNode0080
  rw [ProductNode0001Value,ProductNode0079Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1111161887 432813162 1589330173 1583790153 0 0 0 0 95850780 1438000786 729476296 138248381 0 0 0 0 1011019457 1236872637 456816435 1776033700 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0080Value
def ProductNode0081 : WideExact := ProductNode0000 * ProductNode0080
theorem ProductNode0081Value : ProductNode0081 = (word 446113096 1986246407 357001282 678732003 0 0 0 0) := by
  unfold ProductNode0081
  rw [ProductNode0000Value,ProductNode0080Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 284789395 150315425 1048048218 1349337991 0 0 0 0 1011019457 1236872637 456816435 1776033700 0 0 0 0 446113096 1986246407 357001282 678732003 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0081Value
def ProductNode0082 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode0080
theorem ProductNode0082Value : ProductNode0082 = (word 564906361 1398109877 99815153 1097301697 0 0 0 0) := by
  unfold ProductNode0082
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode0080Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 1011019457 1236872637 456816435 1776033700 0 0 0 0 564906361 1398109877 99815153 1097301697 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0082Value
def ProductNode0083 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode0079
theorem ProductNode0083Value : ProductNode0083 = (word 1232314970 201128149 272659861 509698328 0 0 0 0) := by
  unfold ProductNode0083
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode0079Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 95850780 1438000786 729476296 138248381 0 0 0 0 1232314970 201128149 272659861 509698328 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0083Value
def ProductNode0084 : WideExact := ProductNode0000 * ProductNode0083
theorem ProductNode0084Value : ProductNode0084 = (word 1314863877 1779052587 891468184 1724953508 0 0 0 0) := by
  unfold ProductNode0084
  rw [ProductNode0000Value,ProductNode0083Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 284789395 150315425 1048048218 1349337991 0 0 0 0 1232314970 201128149 272659861 509698328 0 0 0 0 1314863877 1779052587 891468184 1724953508 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0084Value
def ProductNode0085 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode0083
theorem ProductNode0085Value : ProductNode0085 = (word 2064934740 569559209 1528675324 932228467 0 0 0 0) := by
  unfold ProductNode0085
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode0083Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 1232314970 201128149 272659861 509698328 0 0 0 0 2064934740 569559209 1528675324 932228467 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0085Value
def ProductNode0086 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode0070
theorem ProductNode0086Value : ProductNode0086 = (word 877139209 1409572677 1496177922 1249400616 0 0 0 0) := by
  unfold ProductNode0086
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode0070Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 488134743 282955627 892637400 1526782280 0 0 0 0 877139209 1409572677 1496177922 1249400616 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0086Value
def ProductNode0087 : WideExact := ProductNode0002 * ProductNode0086
theorem ProductNode0087Value : ProductNode0087 = (word 284753206 704663055 254836948 1327090190 0 0 0 0) := by
  unfold ProductNode0087
  rw [ProductNode0002Value,ProductNode0086Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1269750089 385986535 531070076 1967866880 0 0 0 0 877139209 1409572677 1496177922 1249400616 0 0 0 0 284753206 704663055 254836948 1327090190 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0087Value
def ProductNode0088 : WideExact := ProductNode0001 * ProductNode0087
theorem ProductNode0088Value : ProductNode0088 = (word 665187159 1484249008 1979646878 1413622004 0 0 0 0) := by
  unfold ProductNode0088
  rw [ProductNode0001Value,ProductNode0087Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1111161887 432813162 1589330173 1583790153 0 0 0 0 284753206 704663055 254836948 1327090190 0 0 0 0 665187159 1484249008 1979646878 1413622004 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0088Value
def ProductNode0089 : WideExact := ProductNode0000 * ProductNode0088
theorem ProductNode0089Value : ProductNode0089 = (word 1940628396 2094218137 1038957420 1608280146 0 0 0 0) := by
  unfold ProductNode0089
  rw [ProductNode0000Value,ProductNode0088Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 284789395 150315425 1048048218 1349337991 0 0 0 0 665187159 1484249008 1979646878 1413622004 0 0 0 0 1940628396 2094218137 1038957420 1608280146 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0089Value
def ProductNode0090 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode0088
theorem ProductNode0090Value : ProductNode0090 = (word 872042410 1537514518 940689458 1952825505 0 0 0 0) := by
  unfold ProductNode0090
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode0088Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 665187159 1484249008 1979646878 1413622004 0 0 0 0 872042410 1537514518 940689458 1952825505 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0090Value
def ProductNode0091 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode0087
theorem ProductNode0091Value : ProductNode0091 = (word 1767049694 1367897694 422673717 2060951833 0 0 0 0) := by
  unfold ProductNode0091
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode0087Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 284753206 704663055 254836948 1327090190 0 0 0 0 1767049694 1367897694 422673717 2060951833 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0091Value
def ProductNode0092 : WideExact := ProductNode0000 * ProductNode0091
theorem ProductNode0092Value : ProductNode0092 = (word 721583224 1485090148 1246157739 1158481352 0 0 0 0) := by
  unfold ProductNode0092
  rw [ProductNode0000Value,ProductNode0091Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 284789395 150315425 1048048218 1349337991 0 0 0 0 1767049694 1367897694 422673717 2060951833 0 0 0 0 721583224 1485090148 1246157739 1158481352 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0092Value
def ProductNode0093 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode0091
theorem ProductNode0093Value : ProductNode0093 = (word 1045466470 2030291193 1323999625 902470481 0 0 0 0) := by
  unfold ProductNode0093
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode0091Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 1767049694 1367897694 422673717 2060951833 0 0 0 0 1045466470 2030291193 1323999625 902470481 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0093Value
def ProductNode0094 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode0086
theorem ProductNode0094Value : ProductNode0094 = (word 592386003 704909622 1241340974 2069794073 0 0 0 0) := by
  unfold ProductNode0094
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode0086Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 877139209 1409572677 1496177922 1249400616 0 0 0 0 592386003 704909622 1241340974 2069794073 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0094Value
def ProductNode0095 : WideExact := ProductNode0001 * ProductNode0094
theorem ProductNode0095Value : ProductNode0095 = (word 330356681 890716254 1843462208 1420896915 0 0 0 0) := by
  unfold ProductNode0095
  rw [ProductNode0001Value,ProductNode0094Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1111161887 432813162 1589330173 1583790153 0 0 0 0 592386003 704909622 1241340974 2069794073 0 0 0 0 330356681 890716254 1843462208 1420896915 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0095Value
def ProductNode0096 : WideExact := ProductNode0000 * ProductNode0095
theorem ProductNode0096Value : ProductNode0096 = (word 917280647 1307535573 1125039754 2110751218 0 0 0 0) := by
  unfold ProductNode0096
  rw [ProductNode0000Value,ProductNode0095Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 284789395 150315425 1048048218 1349337991 0 0 0 0 330356681 890716254 1843462208 1420896915 0 0 0 0 917280647 1307535573 1125039754 2110751218 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0096Value
def ProductNode0097 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode0095
theorem ProductNode0097Value : ProductNode0097 = (word 1560559681 1730664328 718422454 1457629344 0 0 0 0) := by
  unfold ProductNode0097
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode0095Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 330356681 890716254 1843462208 1420896915 0 0 0 0 1560559681 1730664328 718422454 1457629344 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0097Value
def ProductNode0098 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode0094
theorem ProductNode0098Value : ProductNode0098 = (word 262029322 1961677015 1545362413 648897158 0 0 0 0) := by
  unfold ProductNode0098
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode0094Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 592386003 704909622 1241340974 2069794073 0 0 0 0 262029322 1961677015 1545362413 648897158 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0098Value
def ProductNode0099 : WideExact := ProductNode0000 * ProductNode0098
theorem ProductNode0099Value : ProductNode0099 = (word 1992115330 774739182 1585604429 2130892901 0 0 0 0) := by
  unfold ProductNode0099
  rw [ProductNode0000Value,ProductNode0098Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 284789395 150315425 1048048218 1349337991 0 0 0 0 262029322 1961677015 1545362413 648897158 0 0 0 0 1992115330 774739182 1585604429 2130892901 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0099Value
def ProductNode0100 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode0098
theorem ProductNode0100Value : ProductNode0100 = (word 417397639 1186937833 2107241631 665487904 0 0 0 0) := by
  unfold ProductNode0100
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode0098Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 262029322 1961677015 1545362413 648897158 0 0 0 0 417397639 1186937833 2107241631 665487904 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0100Value
def ProductNode0101 : WideExact := (LiteralOpeningView.eK Final04Point) * ProductNode0069
theorem ProductNode0101Value : ProductNode0101 = (word 151719597 1222658002 1976304239 1336351868 0 0 0 0) := by
  unfold ProductNode0101
  rw [show (LiteralOpeningView.eK Final04Point) = (word 1543668522 434820608 1161443958 1210119455 0 0 0 0) from rfl]
  rw [ProductNode0069Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1543668522 434820608 1161443958 1210119455 0 0 0 0 639854340 1505613629 721457992 715650501 0 0 0 0 151719597 1222658002 1976304239 1336351868 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0101Value
def ProductNode0102 : WideExact := ProductNode0003 * ProductNode0101
theorem ProductNode0102Value : ProductNode0102 = (word 994994255 1444452955 772600057 1441101745 0 0 0 0) := by
  unfold ProductNode0102
  rw [ProductNode0003Value,ProductNode0101Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1384513091 1959066186 942373236 670261687 0 0 0 0 151719597 1222658002 1976304239 1336351868 0 0 0 0 994994255 1444452955 772600057 1441101745 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0102Value
def ProductNode0103 : WideExact := ProductNode0002 * ProductNode0102
theorem ProductNode0103Value : ProductNode0103 = (word 1508362978 1242567472 1552941097 1177323214 0 0 0 0) := by
  unfold ProductNode0103
  rw [ProductNode0002Value,ProductNode0102Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1269750089 385986535 531070076 1967866880 0 0 0 0 994994255 1444452955 772600057 1441101745 0 0 0 0 1508362978 1242567472 1552941097 1177323214 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0103Value
def ProductNode0104 : WideExact := ProductNode0001 * ProductNode0103
theorem ProductNode0104Value : ProductNode0104 = (word 531003635 1251797823 620069811 1239637624 0 0 0 0) := by
  unfold ProductNode0104
  rw [ProductNode0001Value,ProductNode0103Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1111161887 432813162 1589330173 1583790153 0 0 0 0 1508362978 1242567472 1552941097 1177323214 0 0 0 0 531003635 1251797823 620069811 1239637624 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0104Value
def ProductNode0105 : WideExact := ProductNode0000 * ProductNode0104
theorem ProductNode0105Value : ProductNode0105 = (word 1452173674 1198616994 1774989684 1311486685 0 0 0 0) := by
  unfold ProductNode0105
  rw [ProductNode0000Value,ProductNode0104Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 284789395 150315425 1048048218 1349337991 0 0 0 0 531003635 1251797823 620069811 1239637624 0 0 0 0 1452173674 1198616994 1774989684 1311486685 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0105Value
def ProductNode0106 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode0104
theorem ProductNode0106Value : ProductNode0106 = (word 1226313608 53180829 992563774 2075634586 0 0 0 0) := by
  unfold ProductNode0106
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode0104Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 531003635 1251797823 620069811 1239637624 0 0 0 0 1226313608 53180829 992563774 2075634586 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0106Value
def ProductNode0107 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode0103
theorem ProductNode0107Value : ProductNode0107 = (word 977359343 2138253296 932871286 2085169237 0 0 0 0) := by
  unfold ProductNode0107
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode0103Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 1508362978 1242567472 1552941097 1177323214 0 0 0 0 977359343 2138253296 932871286 2085169237 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0107Value
def ProductNode0108 : WideExact := ProductNode0000 * ProductNode0107
theorem ProductNode0108Value : ProductNode0108 = (word 445489848 191477991 1493579520 2070590542 0 0 0 0) := by
  unfold ProductNode0108
  rw [ProductNode0000Value,ProductNode0107Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 284789395 150315425 1048048218 1349337991 0 0 0 0 977359343 2138253296 932871286 2085169237 0 0 0 0 445489848 191477991 1493579520 2070590542 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0108Value
def ProductNode0109 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode0107
theorem ProductNode0109Value : ProductNode0109 = (word 531869495 1946775305 1586775413 14578695 0 0 0 0) := by
  unfold ProductNode0109
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode0107Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 977359343 2138253296 932871286 2085169237 0 0 0 0 531869495 1946775305 1586775413 14578695 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0109Value
def ProductNode0110 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode0102
theorem ProductNode0110Value : ProductNode0110 = (word 1634114924 201885483 1367142607 263778531 0 0 0 0) := by
  unfold ProductNode0110
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode0102Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 994994255 1444452955 772600057 1441101745 0 0 0 0 1634114924 201885483 1367142607 263778531 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0110Value
def ProductNode0111 : WideExact := ProductNode0001 * ProductNode0110
theorem ProductNode0111Value : ProductNode0111 = (word 1197946897 754258016 1439884848 652910704 0 0 0 0) := by
  unfold ProductNode0111
  rw [ProductNode0001Value,ProductNode0110Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1111161887 432813162 1589330173 1583790153 0 0 0 0 1634114924 201885483 1367142607 263778531 0 0 0 0 1197946897 754258016 1439884848 652910704 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0111Value
def ProductNode0112 : WideExact := ProductNode0000 * ProductNode0111
theorem ProductNode0112Value : ProductNode0112 = (word 1076951865 1081592492 1648914391 1158764736 0 0 0 0) := by
  unfold ProductNode0112
  rw [ProductNode0000Value,ProductNode0111Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 284789395 150315425 1048048218 1349337991 0 0 0 0 1197946897 754258016 1439884848 652910704 0 0 0 0 1076951865 1081592492 1648914391 1158764736 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0112Value
def ProductNode0113 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode0111
theorem ProductNode0113Value : ProductNode0113 = (word 120995032 1820149171 1938454104 1641629615 0 0 0 0) := by
  unfold ProductNode0113
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode0111Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 1197946897 754258016 1439884848 652910704 0 0 0 0 120995032 1820149171 1938454104 1641629615 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0113Value
def ProductNode0114 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode0110
theorem ProductNode0114Value : ProductNode0114 = (word 436168027 1595111114 2074741406 1758351474 0 0 0 0) := by
  unfold ProductNode0114
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode0110Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 1634114924 201885483 1367142607 263778531 0 0 0 0 436168027 1595111114 2074741406 1758351474 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0114Value
def ProductNode0115 : WideExact := ProductNode0000 * ProductNode0114
theorem ProductNode0115Value : ProductNode0115 = (word 1475071721 1597659389 1277571840 97718063 0 0 0 0) := by
  unfold ProductNode0115
  rw [ProductNode0000Value,ProductNode0114Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 284789395 150315425 1048048218 1349337991 0 0 0 0 436168027 1595111114 2074741406 1758351474 0 0 0 0 1475071721 1597659389 1277571840 97718063 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0115Value
def ProductNode0116 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode0114
theorem ProductNode0116Value : ProductNode0116 = (word 1108579953 2144935372 797169566 1660633411 0 0 0 0) := by
  unfold ProductNode0116
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode0114Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 436168027 1595111114 2074741406 1758351474 0 0 0 0 1108579953 2144935372 797169566 1660633411 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0116Value
def ProductNode0117 : WideExact := (LiteralOpeningView.eK Final03Point) * ProductNode0101
theorem ProductNode0117Value : ProductNode0117 = (word 1304208989 1925688694 1203704182 2042733770 0 0 0 0) := by
  unfold ProductNode0117
  rw [show (LiteralOpeningView.eK Final03Point) = (word 762970557 188417461 1205110411 1477221960 0 0 0 0) from rfl]
  rw [ProductNode0101Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 762970557 188417461 1205110411 1477221960 0 0 0 0 151719597 1222658002 1976304239 1336351868 0 0 0 0 1304208989 1925688694 1203704182 2042733770 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0117Value
def ProductNode0118 : WideExact := ProductNode0002 * ProductNode0117
theorem ProductNode0118Value : ProductNode0118 = (word 1729586165 1181779209 434206265 1739212287 0 0 0 0) := by
  unfold ProductNode0118
  rw [ProductNode0002Value,ProductNode0117Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1269750089 385986535 531070076 1967866880 0 0 0 0 1304208989 1925688694 1203704182 2042733770 0 0 0 0 1729586165 1181779209 434206265 1739212287 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0118Value
def ProductNode0119 : WideExact := ProductNode0001 * ProductNode0118
theorem ProductNode0119Value : ProductNode0119 = (word 79824235 1174010398 1565173408 38064899 0 0 0 0) := by
  unfold ProductNode0119
  rw [ProductNode0001Value,ProductNode0118Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1111161887 432813162 1589330173 1583790153 0 0 0 0 1729586165 1181779209 434206265 1739212287 0 0 0 0 79824235 1174010398 1565173408 38064899 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0119Value
def ProductNode0120 : WideExact := ProductNode0000 * ProductNode0119
theorem ProductNode0120Value : ProductNode0120 = (word 652707066 389405431 1443342577 261426509 0 0 0 0) := by
  unfold ProductNode0120
  rw [ProductNode0000Value,ProductNode0119Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 284789395 150315425 1048048218 1349337991 0 0 0 0 79824235 1174010398 1565173408 38064899 0 0 0 0 652707066 389405431 1443342577 261426509 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0120Value
def ProductNode0121 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode0119
theorem ProductNode0121Value : ProductNode0121 = (word 1574600816 784604967 121830831 1924122037 0 0 0 0) := by
  unfold ProductNode0121
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode0119Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 79824235 1174010398 1565173408 38064899 0 0 0 0 1574600816 784604967 121830831 1924122037 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0121Value
def ProductNode0122 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode0118
theorem ProductNode0122Value : ProductNode0122 = (word 1649761930 7768811 1016516504 1701147388 0 0 0 0) := by
  unfold ProductNode0122
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode0118Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 1729586165 1181779209 434206265 1739212287 0 0 0 0 1649761930 7768811 1016516504 1701147388 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0122Value
def ProductNode0123 : WideExact := ProductNode0000 * ProductNode0122
theorem ProductNode0123Value : ProductNode0123 = (word 1804105036 2144957878 2102154810 2041327196 0 0 0 0) := by
  unfold ProductNode0123
  rw [ProductNode0000Value,ProductNode0122Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 284789395 150315425 1048048218 1349337991 0 0 0 0 1649761930 7768811 1016516504 1701147388 0 0 0 0 1804105036 2144957878 2102154810 2041327196 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0123Value
def ProductNode0124 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode0122
theorem ProductNode0124Value : ProductNode0124 = (word 1993140541 10294580 1061845341 1807303839 0 0 0 0) := by
  unfold ProductNode0124
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode0122Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 1649761930 7768811 1016516504 1701147388 0 0 0 0 1993140541 10294580 1061845341 1807303839 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0124Value
def ProductNode0125 : WideExact := (LiteralOpeningView.eK Final02Point) * ProductNode0117
theorem ProductNode0125Value : ProductNode0125 = (word 1722106471 743909485 769497917 303521483 0 0 0 0) := by
  unfold ProductNode0125
  rw [show (LiteralOpeningView.eK Final02Point) = (word 877733559 1761497112 1616413571 179616767 0 0 0 0) from rfl]
  rw [ProductNode0117Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 877733559 1761497112 1616413571 179616767 0 0 0 0 1304208989 1925688694 1203704182 2042733770 0 0 0 0 1722106471 743909485 769497917 303521483 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0125Value
def ProductNode0126 : WideExact := ProductNode0001 * ProductNode0125
theorem ProductNode0126Value : ProductNode0126 = (word 1458920809 330651966 1743898114 703174680 0 0 0 0) := by
  unfold ProductNode0126
  rw [ProductNode0001Value,ProductNode0125Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1111161887 432813162 1589330173 1583790153 0 0 0 0 1722106471 743909485 769497917 303521483 0 0 0 0 1458920809 330651966 1743898114 703174680 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0126Value
def ProductNode0127 : WideExact := ProductNode0000 * ProductNode0126
theorem ProductNode0127Value : ProductNode0127 = (word 1637568916 152189178 1977604284 982067647 0 0 0 0) := by
  unfold ProductNode0127
  rw [ProductNode0000Value,ProductNode0126Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 284789395 150315425 1048048218 1349337991 0 0 0 0 1458920809 330651966 1743898114 703174680 0 0 0 0 1637568916 152189178 1977604284 982067647 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0127Value
def ProductNode0128 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode0126
theorem ProductNode0128Value : ProductNode0128 = (word 1968835540 178462788 1913777477 1868590680 0 0 0 0) := by
  unfold ProductNode0128
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode0126Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 1458920809 330651966 1743898114 703174680 0 0 0 0 1968835540 178462788 1913777477 1868590680 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0128Value
def ProductNode0129 : WideExact := (LiteralOpeningView.eK Final01Point) * ProductNode0125
theorem ProductNode0129Value : ProductNode0129 = (word 263185662 413257519 1173083450 1747830450 0 0 0 0) := by
  unfold ProductNode0129
  rw [show (LiteralOpeningView.eK Final01Point) = (word 1036321761 1714670485 558153474 563693494 0 0 0 0) from rfl]
  rw [ProductNode0125Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1036321761 1714670485 558153474 563693494 0 0 0 0 1722106471 743909485 769497917 303521483 0 0 0 0 263185662 413257519 1173083450 1747830450 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0129Value
def ProductNode0130 : WideExact := ProductNode0000 * ProductNode0129
theorem ProductNode0130Value : ProductNode0130 = (word 47736253 1412385169 1118149702 880191091 0 0 0 0) := by
  unfold ProductNode0130
  rw [ProductNode0000Value,ProductNode0129Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 284789395 150315425 1048048218 1349337991 0 0 0 0 263185662 413257519 1173083450 1747830450 0 0 0 0 47736253 1412385169 1118149702 880191091 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0130Value
def ProductNode0131 : WideExact := (LiteralOpeningView.eK Final00Point) * ProductNode0129
theorem ProductNode0131Value : ProductNode0131 = (word 215449409 1148355997 54933748 867639359 0 0 0 0) := by
  unfold ProductNode0131
  rw [show (LiteralOpeningView.eK Final00Point) = (word 1862694253 1997168222 1099435429 798145656 0 0 0 0) from rfl]
  rw [ProductNode0129Value]
  exact by
    simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using (first_muladd_remainders 0 0 0 0 0 0 0 0 1862694253 1997168222 1099435429 798145656 0 0 0 0 263185662 413257519 1173083450 1747830450 0 0 0 0 215449409 1148355997 54933748 867639359 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0131Value
def ProductNode0132 : WideExact := (word 0 0 0 0 0 0 0 0) + (word 0 0 0 0 0 0 0 0)
theorem ProductNode0132Value : ProductNode0132 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0132
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0132Value
def ProductNode0133 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0132
theorem ProductNode0133Value : ProductNode0133 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0133
  rw [ProductNode0132Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0133Value
def ProductNode0134 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0133
theorem ProductNode0134Value : ProductNode0134 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0134
  rw [ProductNode0133Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0134Value
def ProductNode0135 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0134
theorem ProductNode0135Value : ProductNode0135 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0135
  rw [ProductNode0134Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0135Value
def ProductNode0136 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0135
theorem ProductNode0136Value : ProductNode0136 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0136
  rw [ProductNode0135Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0136Value
def ProductNode0137 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0136
theorem ProductNode0137Value : ProductNode0137 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0137
  rw [ProductNode0136Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0137Value
def ProductNode0138 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0137
theorem ProductNode0138Value : ProductNode0138 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0138
  rw [ProductNode0137Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0138Value
def ProductNode0139 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0138
theorem ProductNode0139Value : ProductNode0139 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0139
  rw [ProductNode0138Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0139Value
def ProductNode0140 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0139
theorem ProductNode0140Value : ProductNode0140 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0140
  rw [ProductNode0139Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0140Value
def ProductNode0141 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0140
theorem ProductNode0141Value : ProductNode0141 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0141
  rw [ProductNode0140Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0141Value
def ProductNode0142 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0141
theorem ProductNode0142Value : ProductNode0142 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0142
  rw [ProductNode0141Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0142Value
def ProductNode0143 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0142
theorem ProductNode0143Value : ProductNode0143 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0143
  rw [ProductNode0142Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0143Value
def ProductNode0144 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0143
theorem ProductNode0144Value : ProductNode0144 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0144
  rw [ProductNode0143Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0144Value
def ProductNode0145 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0144
theorem ProductNode0145Value : ProductNode0145 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0145
  rw [ProductNode0144Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0145Value
def ProductNode0146 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0145
theorem ProductNode0146Value : ProductNode0146 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0146
  rw [ProductNode0145Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0146Value
def ProductNode0147 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0146
theorem ProductNode0147Value : ProductNode0147 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0147
  rw [ProductNode0146Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0147Value
def ProductNode0148 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0147
theorem ProductNode0148Value : ProductNode0148 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0148
  rw [ProductNode0147Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0148Value
def ProductNode0149 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0148
theorem ProductNode0149Value : ProductNode0149 = (word 0 0 0 0 0 0 0 0) := by
  unfold ProductNode0149
  rw [ProductNode0148Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0149Value
end AspisRefine.PinnedArithmetic
