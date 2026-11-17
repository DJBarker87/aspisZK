import AspisPinnedProductChunk03
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1
def ProductNode0300 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0299
theorem ProductNode0300Value : ProductNode0300 = (word 1604973308 915732769 1074092484 1674086800 0 0 0 0) := by
  unfold ProductNode0300
  rw [ProductNode0299Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0300Value
def ProductNode0301 : WideExact := ProductNode0026 + ProductNode0300
theorem ProductNode0301Value : ProductNode0301 = (word 824400748 89207367 1624323102 11411446 0 0 0 0) := by
  unfold ProductNode0301
  rw [ProductNode0026Value,ProductNode0300Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1366911087 1320958245 550230618 484808293 0 0 0 0 1 0 0 0 0 0 0 0 1604973308 915732769 1074092484 1674086800 0 0 0 0 824400748 89207367 1624323102 11411446 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0301Value
def ProductNode0302 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0301
theorem ProductNode0302Value : ProductNode0302 = (word 824400748 89207367 1624323102 11411446 0 0 0 0) := by
  unfold ProductNode0302
  rw [ProductNode0301Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0302Value
def ProductNode0303 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0302
theorem ProductNode0303Value : ProductNode0303 = (word 824400748 89207367 1624323102 11411446 0 0 0 0) := by
  unfold ProductNode0303
  rw [ProductNode0302Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0303Value
def ProductNode0304 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0303
theorem ProductNode0304Value : ProductNode0304 = (word 824400748 89207367 1624323102 11411446 0 0 0 0) := by
  unfold ProductNode0304
  rw [ProductNode0303Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0304Value
def ProductNode0305 : WideExact := ProductNode0018 + ProductNode0304
theorem ProductNode0305Value : ProductNode0305 = (word 112144567 1824141465 270931512 543597781 0 0 0 0) := by
  unfold ProductNode0305
  rw [ProductNode0018Value,ProductNode0304Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1435227466 1734934098 794092057 532186335 0 0 0 0 1 0 0 0 0 0 0 0 824400748 89207367 1624323102 11411446 0 0 0 0 112144567 1824141465 270931512 543597781 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0305Value
def ProductNode0306 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0305
theorem ProductNode0306Value : ProductNode0306 = (word 112144567 1824141465 270931512 543597781 0 0 0 0) := by
  unfold ProductNode0306
  rw [ProductNode0305Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0306Value
def ProductNode0307 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0306
theorem ProductNode0307Value : ProductNode0307 = (word 112144567 1824141465 270931512 543597781 0 0 0 0) := by
  unfold ProductNode0307
  rw [ProductNode0306Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0307Value
def ProductNode0308 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0307
theorem ProductNode0308Value : ProductNode0308 = (word 112144567 1824141465 270931512 543597781 0 0 0 0) := by
  unfold ProductNode0308
  rw [ProductNode0307Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0308Value
def ProductNode0309 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0308
theorem ProductNode0309Value : ProductNode0309 = (word 112144567 1824141465 270931512 543597781 0 0 0 0) := by
  unfold ProductNode0309
  rw [ProductNode0308Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0309Value
def ProductNode0310 : WideExact := ProductNode0123 + ProductNode0136
theorem ProductNode0310Value : ProductNode0310 = (word 1804105036 2144957878 2102154810 2041327196 0 0 0 0) := by
  unfold ProductNode0310
  rw [ProductNode0123Value,ProductNode0136Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0310Value
def ProductNode0311 : WideExact := ProductNode0121 + ProductNode0310
theorem ProductNode0311Value : ProductNode0311 = (word 1231222205 782079198 76501994 1817965586 0 0 0 0) := by
  unfold ProductNode0311
  rw [ProductNode0121Value,ProductNode0310Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1574600816 784604967 121830831 1924122037 0 0 0 0 1 0 0 0 0 0 0 0 1804105036 2144957878 2102154810 2041327196 0 0 0 0 1231222205 782079198 76501994 1817965586 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0311Value
def ProductNode0312 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0311
theorem ProductNode0312Value : ProductNode0312 = (word 1231222205 782079198 76501994 1817965586 0 0 0 0) := by
  unfold ProductNode0312
  rw [ProductNode0311Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0312Value
def ProductNode0313 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0312
theorem ProductNode0313Value : ProductNode0313 = (word 1231222205 782079198 76501994 1817965586 0 0 0 0) := by
  unfold ProductNode0313
  rw [ProductNode0312Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0313Value
def ProductNode0314 : WideExact := ProductNode0115 + ProductNode0313
theorem ProductNode0314Value : ProductNode0314 = (word 558810279 232254940 1354073834 1915683649 0 0 0 0) := by
  unfold ProductNode0314
  rw [ProductNode0115Value,ProductNode0313Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1475071721 1597659389 1277571840 97718063 0 0 0 0 1 0 0 0 0 0 0 0 1231222205 782079198 76501994 1817965586 0 0 0 0 558810279 232254940 1354073834 1915683649 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0314Value
def ProductNode0315 : WideExact := ProductNode0113 + ProductNode0314
theorem ProductNode0315Value : ProductNode0315 = (word 679805311 2052404111 1145044291 1409829617 0 0 0 0) := by
  unfold ProductNode0315
  rw [ProductNode0113Value,ProductNode0314Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 120995032 1820149171 1938454104 1641629615 0 0 0 0 1 0 0 0 0 0 0 0 558810279 232254940 1354073834 1915683649 0 0 0 0 679805311 2052404111 1145044291 1409829617 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0315Value
def ProductNode0316 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0315
theorem ProductNode0316Value : ProductNode0316 = (word 679805311 2052404111 1145044291 1409829617 0 0 0 0) := by
  unfold ProductNode0316
  rw [ProductNode0315Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0316Value
def ProductNode0317 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0316
theorem ProductNode0317Value : ProductNode0317 = (word 679805311 2052404111 1145044291 1409829617 0 0 0 0) := by
  unfold ProductNode0317
  rw [ProductNode0316Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0317Value
def ProductNode0318 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0317
theorem ProductNode0318Value : ProductNode0318 = (word 679805311 2052404111 1145044291 1409829617 0 0 0 0) := by
  unfold ProductNode0318
  rw [ProductNode0317Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0318Value
def ProductNode0319 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0318
theorem ProductNode0319Value : ProductNode0319 = (word 679805311 2052404111 1145044291 1409829617 0 0 0 0) := by
  unfold ProductNode0319
  rw [ProductNode0318Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0319Value
def ProductNode0320 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0319
theorem ProductNode0320Value : ProductNode0320 = (word 679805311 2052404111 1145044291 1409829617 0 0 0 0) := by
  unfold ProductNode0320
  rw [ProductNode0319Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0320Value
def ProductNode0321 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0320
theorem ProductNode0321Value : ProductNode0321 = (word 679805311 2052404111 1145044291 1409829617 0 0 0 0) := by
  unfold ProductNode0321
  rw [ProductNode0320Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0321Value
def ProductNode0322 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0321
theorem ProductNode0322Value : ProductNode0322 = (word 679805311 2052404111 1145044291 1409829617 0 0 0 0) := by
  unfold ProductNode0322
  rw [ProductNode0321Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0322Value
def ProductNode0323 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0322
theorem ProductNode0323Value : ProductNode0323 = (word 679805311 2052404111 1145044291 1409829617 0 0 0 0) := by
  unfold ProductNode0323
  rw [ProductNode0322Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0323Value
def ProductNode0324 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0323
theorem ProductNode0324Value : ProductNode0324 = (word 679805311 2052404111 1145044291 1409829617 0 0 0 0) := by
  unfold ProductNode0324
  rw [ProductNode0323Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0324Value
def ProductNode0325 : WideExact := ProductNode0093 + ProductNode0324
theorem ProductNode0325Value : ProductNode0325 = (word 1725271781 1935211657 321560269 164816451 0 0 0 0) := by
  unfold ProductNode0325
  rw [ProductNode0093Value,ProductNode0324Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1045466470 2030291193 1323999625 902470481 0 0 0 0 1 0 0 0 0 0 0 0 679805311 2052404111 1145044291 1409829617 0 0 0 0 1725271781 1935211657 321560269 164816451 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0325Value
def ProductNode0326 : WideExact := ProductNode0092 + ProductNode0325
theorem ProductNode0326Value : ProductNode0326 = (word 299371358 1272818158 1567718008 1323297803 0 0 0 0) := by
  unfold ProductNode0326
  rw [ProductNode0092Value,ProductNode0325Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 721583224 1485090148 1246157739 1158481352 0 0 0 0 1 0 0 0 0 0 0 0 1725271781 1935211657 321560269 164816451 0 0 0 0 299371358 1272818158 1567718008 1323297803 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0326Value
def ProductNode0327 : WideExact := ProductNode0090 + ProductNode0326
theorem ProductNode0327Value : ProductNode0327 = (word 1171413768 662849029 360923819 1128639661 0 0 0 0) := by
  unfold ProductNode0327
  rw [ProductNode0090Value,ProductNode0326Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 872042410 1537514518 940689458 1952825505 0 0 0 0 1 0 0 0 0 0 0 0 299371358 1272818158 1567718008 1323297803 0 0 0 0 1171413768 662849029 360923819 1128639661 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0327Value
def ProductNode0328 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0327
theorem ProductNode0328Value : ProductNode0328 = (word 1171413768 662849029 360923819 1128639661 0 0 0 0) := by
  unfold ProductNode0328
  rw [ProductNode0327Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0328Value
def ProductNode0329 : WideExact := ProductNode0085 + ProductNode0328
theorem ProductNode0329Value : ProductNode0329 = (word 1088864861 1232408238 1889599143 2060868128 0 0 0 0) := by
  unfold ProductNode0329
  rw [ProductNode0085Value,ProductNode0328Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 2064934740 569559209 1528675324 932228467 0 0 0 0 1 0 0 0 0 0 0 0 1171413768 662849029 360923819 1128639661 0 0 0 0 1088864861 1232408238 1889599143 2060868128 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0329Value
def ProductNode0330 : WideExact := ProductNode0084 + ProductNode0329
theorem ProductNode0330Value : ProductNode0330 = (word 256245091 863977178 633583680 1638337989 0 0 0 0) := by
  unfold ProductNode0330
  rw [ProductNode0084Value,ProductNode0329Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1314863877 1779052587 891468184 1724953508 0 0 0 0 1 0 0 0 0 0 0 0 1088864861 1232408238 1889599143 2060868128 0 0 0 0 256245091 863977178 633583680 1638337989 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0330Value
def ProductNode0331 : WideExact := ProductNode0082 + ProductNode0330
theorem ProductNode0331Value : ProductNode0331 = (word 821151452 114603408 733398833 588156039 0 0 0 0) := by
  unfold ProductNode0331
  rw [ProductNode0082Value,ProductNode0330Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 564906361 1398109877 99815153 1097301697 0 0 0 0 1 0 0 0 0 0 0 0 256245091 863977178 633583680 1638337989 0 0 0 0 821151452 114603408 733398833 588156039 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0331Value
def ProductNode0332 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0331
theorem ProductNode0332Value : ProductNode0332 = (word 821151452 114603408 733398833 588156039 0 0 0 0) := by
  unfold ProductNode0332
  rw [ProductNode0331Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0332Value
def ProductNode0333 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0332
theorem ProductNode0333Value : ProductNode0333 = (word 821151452 114603408 733398833 588156039 0 0 0 0) := by
  unfold ProductNode0333
  rw [ProductNode0332Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0333Value
def ProductNode0334 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0333
theorem ProductNode0334Value : ProductNode0334 = (word 821151452 114603408 733398833 588156039 0 0 0 0) := by
  unfold ProductNode0334
  rw [ProductNode0333Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0334Value
def ProductNode0335 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0334
theorem ProductNode0335Value : ProductNode0335 = (word 821151452 114603408 733398833 588156039 0 0 0 0) := by
  unfold ProductNode0335
  rw [ProductNode0334Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0335Value
def ProductNode0336 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0335
theorem ProductNode0336Value : ProductNode0336 = (word 821151452 114603408 733398833 588156039 0 0 0 0) := by
  unfold ProductNode0336
  rw [ProductNode0335Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0336Value
def ProductNode0337 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0336
theorem ProductNode0337Value : ProductNode0337 = (word 821151452 114603408 733398833 588156039 0 0 0 0) := by
  unfold ProductNode0337
  rw [ProductNode0336Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0337Value
def ProductNode0338 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0337
theorem ProductNode0338Value : ProductNode0338 = (word 821151452 114603408 733398833 588156039 0 0 0 0) := by
  unfold ProductNode0338
  rw [ProductNode0337Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0338Value
def ProductNode0339 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0338
theorem ProductNode0339Value : ProductNode0339 = (word 821151452 114603408 733398833 588156039 0 0 0 0) := by
  unfold ProductNode0339
  rw [ProductNode0338Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0339Value
def ProductNode0340 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0339
theorem ProductNode0340Value : ProductNode0340 = (word 821151452 114603408 733398833 588156039 0 0 0 0) := by
  unfold ProductNode0340
  rw [ProductNode0339Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0340Value
def ProductNode0341 : WideExact := ProductNode0061 + ProductNode0340
theorem ProductNode0341Value : ProductNode0341 = (word 1718032373 1423893806 1048854147 886354450 0 0 0 0) := by
  unfold ProductNode0341
  rw [ProductNode0061Value,ProductNode0340Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 896880921 1309290398 315455314 298198411 0 0 0 0 1 0 0 0 0 0 0 0 821151452 114603408 733398833 588156039 0 0 0 0 1718032373 1423893806 1048854147 886354450 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0341Value
def ProductNode0342 : WideExact := ProductNode0060 + ProductNode0341
theorem ProductNode0342Value : ProductNode0342 = (word 704372888 372788907 476824681 1197906904 0 0 0 0) := by
  unfold ProductNode0342
  rw [ProductNode0060Value,ProductNode0341Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1133824162 1096378748 1575454181 311552454 0 0 0 0 1 0 0 0 0 0 0 0 1718032373 1423893806 1048854147 886354450 0 0 0 0 704372888 372788907 476824681 1197906904 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0342Value
def ProductNode0343 : WideExact := ProductNode0058 + ProductNode0342
theorem ProductNode0343Value : ProductNode0343 = (word 1510430625 1873867566 2011801732 1974624964 0 0 0 0) := by
  unfold ProductNode0343
  rw [ProductNode0058Value,ProductNode0342Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 806057737 1501078659 1534977051 776718060 0 0 0 0 1 0 0 0 0 0 0 0 704372888 372788907 476824681 1197906904 0 0 0 0 1510430625 1873867566 2011801732 1974624964 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0343Value
def ProductNode0344 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0343
theorem ProductNode0344Value : ProductNode0344 = (word 1510430625 1873867566 2011801732 1974624964 0 0 0 0) := by
  unfold ProductNode0344
  rw [ProductNode0343Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0344Value
def ProductNode0345 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0344
theorem ProductNode0345Value : ProductNode0345 = (word 1510430625 1873867566 2011801732 1974624964 0 0 0 0) := by
  unfold ProductNode0345
  rw [ProductNode0344Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0345Value
def ProductNode0346 : WideExact := ProductNode0052 + ProductNode0345
theorem ProductNode0346Value : ProductNode0346 = (word 1806033165 1757920161 2103241601 1996138212 0 0 0 0) := by
  unfold ProductNode0346
  rw [ProductNode0052Value,ProductNode0345Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 295602540 2031536242 91439869 21513248 0 0 0 0 1 0 0 0 0 0 0 0 1510430625 1873867566 2011801732 1974624964 0 0 0 0 1806033165 1757920161 2103241601 1996138212 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0346Value
def ProductNode0347 : WideExact := ProductNode0050 + ProductNode0346
theorem ProductNode0347Value : ProductNode0347 = (word 801236034 715806302 1866419189 453553751 0 0 0 0) := by
  unfold ProductNode0347
  rw [ProductNode0050Value,ProductNode0346Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1142686516 1105369788 1910661235 604899186 0 0 0 0 1 0 0 0 0 0 0 0 1806033165 1757920161 2103241601 1996138212 0 0 0 0 801236034 715806302 1866419189 453553751 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0347Value
def ProductNode0348 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0347
theorem ProductNode0348Value : ProductNode0348 = (word 801236034 715806302 1866419189 453553751 0 0 0 0) := by
  unfold ProductNode0348
  rw [ProductNode0347Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0348Value
def ProductNode0349 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0348
theorem ProductNode0349Value : ProductNode0349 = (word 801236034 715806302 1866419189 453553751 0 0 0 0) := by
  unfold ProductNode0349
  rw [ProductNode0348Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0349Value
def ProductNode0350 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0349
theorem ProductNode0350Value : ProductNode0350 = (word 801236034 715806302 1866419189 453553751 0 0 0 0) := by
  unfold ProductNode0350
  rw [ProductNode0349Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0350Value
def ProductNode0351 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0350
theorem ProductNode0351Value : ProductNode0351 = (word 801236034 715806302 1866419189 453553751 0 0 0 0) := by
  unfold ProductNode0351
  rw [ProductNode0350Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0351Value
def ProductNode0352 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0351
theorem ProductNode0352Value : ProductNode0352 = (word 801236034 715806302 1866419189 453553751 0 0 0 0) := by
  unfold ProductNode0352
  rw [ProductNode0351Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0352Value
def ProductNode0353 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0352
theorem ProductNode0353Value : ProductNode0353 = (word 801236034 715806302 1866419189 453553751 0 0 0 0) := by
  unfold ProductNode0353
  rw [ProductNode0352Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0353Value
def ProductNode0354 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0353
theorem ProductNode0354Value : ProductNode0354 = (word 801236034 715806302 1866419189 453553751 0 0 0 0) := by
  unfold ProductNode0354
  rw [ProductNode0353Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0354Value
def ProductNode0355 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0354
theorem ProductNode0355Value : ProductNode0355 = (word 801236034 715806302 1866419189 453553751 0 0 0 0) := by
  unfold ProductNode0355
  rw [ProductNode0354Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0355Value
def ProductNode0356 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0355
theorem ProductNode0356Value : ProductNode0356 = (word 801236034 715806302 1866419189 453553751 0 0 0 0) := by
  unfold ProductNode0356
  rw [ProductNode0355Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0356Value
def ProductNode0357 : WideExact := ProductNode0030 + ProductNode0356
theorem ProductNode0357Value : ProductNode0357 = (word 1653179546 1448108905 882110594 1200396615 0 0 0 0) := by
  unfold ProductNode0357
  rw [ProductNode0030Value,ProductNode0356Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 851943512 732302603 1163175052 746842864 0 0 0 0 1 0 0 0 0 0 0 0 801236034 715806302 1866419189 453553751 0 0 0 0 1653179546 1448108905 882110594 1200396615 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0357Value
def ProductNode0358 : WideExact := ProductNode0029 + ProductNode0357
theorem ProductNode0358Value : ProductNode0358 = (word 1252864909 554654732 855635927 1473965659 0 0 0 0) := by
  unfold ProductNode0358
  rw [ProductNode0029Value,ProductNode0357Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1747169010 1254029474 2121008980 273569044 0 0 0 0 1 0 0 0 0 0 0 0 1653179546 1448108905 882110594 1200396615 0 0 0 0 1252864909 554654732 855635927 1473965659 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0358Value
def ProductNode0359 : WideExact := ProductNode0027 + ProductNode0358
theorem ProductNode0359Value : ProductNode0359 = (word 1147796490 247523491 1708796380 1919680092 0 0 0 0) := by
  unfold ProductNode0359
  rw [ProductNode0027Value,ProductNode0358Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 2042415228 1840352406 853160453 445714433 0 0 0 0 1 0 0 0 0 0 0 0 1252864909 554654732 855635927 1473965659 0 0 0 0 1147796490 247523491 1708796380 1919680092 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0359Value
def ProductNode0360 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0359
theorem ProductNode0360Value : ProductNode0360 = (word 1147796490 247523491 1708796380 1919680092 0 0 0 0) := by
  unfold ProductNode0360
  rw [ProductNode0359Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0360Value
def ProductNode0361 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0360
theorem ProductNode0361Value : ProductNode0361 = (word 1147796490 247523491 1708796380 1919680092 0 0 0 0) := by
  unfold ProductNode0361
  rw [ProductNode0360Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0361Value
def ProductNode0362 : WideExact := ProductNode0021 + ProductNode0361
theorem ProductNode0362Value : ProductNode0362 = (word 1974914407 1046007533 1643304571 1096382752 0 0 0 0) := by
  unfold ProductNode0362
  rw [ProductNode0021Value,ProductNode0361Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 827117917 798484042 2081991838 1324186307 0 0 0 0 1 0 0 0 0 0 0 0 1147796490 247523491 1708796380 1919680092 0 0 0 0 1974914407 1046007533 1643304571 1096382752 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0362Value
def ProductNode0363 : WideExact := ProductNode0019 + ProductNode0362
theorem ProductNode0363Value : ProductNode0363 = (word 101512721 810514607 115017607 1555151101 0 0 0 0) := by
  unfold ProductNode0363
  rw [ProductNode0019Value,ProductNode0362Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 274081961 1911990721 619196683 458768349 0 0 0 0 1 0 0 0 0 0 0 0 1974914407 1046007533 1643304571 1096382752 0 0 0 0 101512721 810514607 115017607 1555151101 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0363Value
def ProductNode0364 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0363
theorem ProductNode0364Value : ProductNode0364 = (word 101512721 810514607 115017607 1555151101 0 0 0 0) := by
  unfold ProductNode0364
  rw [ProductNode0363Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0364Value
def ProductNode0365 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0364
theorem ProductNode0365Value : ProductNode0365 = (word 101512721 810514607 115017607 1555151101 0 0 0 0) := by
  unfold ProductNode0365
  rw [ProductNode0364Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0365Value
def ProductNode0366 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0365
theorem ProductNode0366Value : ProductNode0366 = (word 101512721 810514607 115017607 1555151101 0 0 0 0) := by
  unfold ProductNode0366
  rw [ProductNode0365Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0366Value
def ProductNode0367 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0366
theorem ProductNode0367Value : ProductNode0367 = (word 101512721 810514607 115017607 1555151101 0 0 0 0) := by
  unfold ProductNode0367
  rw [ProductNode0366Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0367Value
def ProductNode0368 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0367
theorem ProductNode0368Value : ProductNode0368 = (word 101512721 810514607 115017607 1555151101 0 0 0 0) := by
  unfold ProductNode0368
  rw [ProductNode0367Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0368Value
def ProductNode0369 : WideExact := ProductNode0124 + ProductNode0135
theorem ProductNode0369Value : ProductNode0369 = (word 1993140541 10294580 1061845341 1807303839 0 0 0 0) := by
  unfold ProductNode0369
  rw [ProductNode0124Value,ProductNode0135Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0369Value
def ProductNode0370 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0369
theorem ProductNode0370Value : ProductNode0370 = (word 1993140541 10294580 1061845341 1807303839 0 0 0 0) := by
  unfold ProductNode0370
  rw [ProductNode0369Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0370Value
def ProductNode0371 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0370
theorem ProductNode0371Value : ProductNode0371 = (word 1993140541 10294580 1061845341 1807303839 0 0 0 0) := by
  unfold ProductNode0371
  rw [ProductNode0370Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0371Value
def ProductNode0372 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0371
theorem ProductNode0372Value : ProductNode0372 = (word 1993140541 10294580 1061845341 1807303839 0 0 0 0) := by
  unfold ProductNode0372
  rw [ProductNode0371Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0372Value
def ProductNode0373 : WideExact := ProductNode0116 + ProductNode0372
theorem ProductNode0373Value : ProductNode0373 = (word 954236847 7746305 1859014907 1320453603 0 0 0 0) := by
  unfold ProductNode0373
  rw [ProductNode0116Value,ProductNode0372Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1108579953 2144935372 797169566 1660633411 0 0 0 0 1 0 0 0 0 0 0 0 1993140541 10294580 1061845341 1807303839 0 0 0 0 954236847 7746305 1859014907 1320453603 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0373Value
def ProductNode0374 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0373
theorem ProductNode0374Value : ProductNode0374 = (word 954236847 7746305 1859014907 1320453603 0 0 0 0) := by
  unfold ProductNode0374
  rw [ProductNode0373Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0374Value
end AspisRefine.PinnedArithmetic
