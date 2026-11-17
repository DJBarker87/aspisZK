import AspisPinnedProductChunk05
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1
def ProductNode0450 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0449
theorem ProductNode0450Value : ProductNode0450 = (word 1722106471 743909485 769497917 303521483 0 0 0 0) := by
  unfold ProductNode0450
  rw [ProductNode0449Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0450Value
def ProductNode0451 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0450
theorem ProductNode0451Value : ProductNode0451 = (word 1722106471 743909485 769497917 303521483 0 0 0 0) := by
  unfold ProductNode0451
  rw [ProductNode0450Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0451Value
def ProductNode0452 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0451
theorem ProductNode0452Value : ProductNode0452 = (word 1722106471 743909485 769497917 303521483 0 0 0 0) := by
  unfold ProductNode0452
  rw [ProductNode0451Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0452Value
def ProductNode0453 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0452
theorem ProductNode0453Value : ProductNode0453 = (word 1722106471 743909485 769497917 303521483 0 0 0 0) := by
  unfold ProductNode0453
  rw [ProductNode0452Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0453Value
def ProductNode0454 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0453
theorem ProductNode0454Value : ProductNode0454 = (word 1722106471 743909485 769497917 303521483 0 0 0 0) := by
  unfold ProductNode0454
  rw [ProductNode0453Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0454Value
def ProductNode0455 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0454
theorem ProductNode0455Value : ProductNode0455 = (word 1722106471 743909485 769497917 303521483 0 0 0 0) := by
  unfold ProductNode0455
  rw [ProductNode0454Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0455Value
def ProductNode0456 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0455
theorem ProductNode0456Value : ProductNode0456 = (word 1722106471 743909485 769497917 303521483 0 0 0 0) := by
  unfold ProductNode0456
  rw [ProductNode0455Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0456Value
def ProductNode0457 : WideExact := ProductNode0078 + ProductNode0456
theorem ProductNode0457Value : ProductNode0457 = (word 1982158069 558901234 981083070 117867498 0 0 0 0) := by
  unfold ProductNode0457
  rw [ProductNode0078Value,ProductNode0456Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 260051598 1962475396 211585153 1961829662 0 0 0 0 1 0 0 0 0 0 0 0 1722106471 743909485 769497917 303521483 0 0 0 0 1982158069 558901234 981083070 117867498 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0457Value
def ProductNode0458 : WideExact := ProductNode0077 + ProductNode0457
theorem ProductNode0458Value : ProductNode0458 = (word 1619104846 863399472 1315475776 1723888482 0 0 0 0) := by
  unfold ProductNode0458
  rw [ProductNode0077Value,ProductNode0457Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1784430424 304498238 334392706 1606020984 0 0 0 0 1 0 0 0 0 0 0 0 1982158069 558901234 981083070 117867498 0 0 0 0 1619104846 863399472 1315475776 1723888482 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0458Value
def ProductNode0459 : WideExact := ProductNode0075 + ProductNode0458
theorem ProductNode0459Value : ProductNode0459 = (word 1720688314 1755945462 342166408 387311384 0 0 0 0) := by
  unfold ProductNode0459
  rw [ProductNode0075Value,ProductNode0458Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 101583468 892545990 1174174279 810906549 0 0 0 0 1 0 0 0 0 0 0 0 1619104846 863399472 1315475776 1723888482 0 0 0 0 1720688314 1755945462 342166408 387311384 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0459Value
def ProductNode0460 : WideExact := ProductNode0074 + ProductNode0459
theorem ProductNode0460Value : ProductNode0460 = (word 1237251225 326775296 1583964746 442654766 0 0 0 0) := by
  unfold ProductNode0460
  rw [ProductNode0074Value,ProductNode0459Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1664046558 718313481 1241798338 55343382 0 0 0 0 1 0 0 0 0 0 0 0 1720688314 1755945462 342166408 387311384 0 0 0 0 1237251225 326775296 1583964746 442654766 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0460Value
def ProductNode0461 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0460
theorem ProductNode0461Value : ProductNode0461 = (word 1237251225 326775296 1583964746 442654766 0 0 0 0) := by
  unfold ProductNode0461
  rw [ProductNode0460Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0461Value
def ProductNode0462 : WideExact := ProductNode0067 + ProductNode0461
theorem ProductNode0462Value : ProductNode0462 = (word 2140642980 1680729170 1003867235 929530472 0 0 0 0) := by
  unfold ProductNode0462
  rw [ProductNode0067Value,ProductNode0461Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 903391755 1353953874 1567386136 486875706 0 0 0 0 1 0 0 0 0 0 0 0 1237251225 326775296 1583964746 442654766 0 0 0 0 2140642980 1680729170 1003867235 929530472 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0462Value
def ProductNode0463 : WideExact := ProductNode0065 + ProductNode0462
theorem ProductNode0463Value : ProductNode0463 = (word 1598908105 2102341041 569776313 429669329 0 0 0 0) := by
  unfold ProductNode0463
  rw [ProductNode0065Value,ProductNode0462Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1605748772 421611871 1713392725 1647622504 0 0 0 0 1 0 0 0 0 0 0 0 2140642980 1680729170 1003867235 929530472 0 0 0 0 1598908105 2102341041 569776313 429669329 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0463Value
def ProductNode0464 : WideExact := ProductNode0064 + ProductNode0463
theorem ProductNode0464Value : ProductNode0464 = (word 1502906401 158673832 1181701772 292834202 0 0 0 0) := by
  unfold ProductNode0464
  rw [ProductNode0064Value,ProductNode0463Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 2051481943 203816438 611925459 2010648520 0 0 0 0 1 0 0 0 0 0 0 0 1598908105 2102341041 569776313 429669329 0 0 0 0 1502906401 158673832 1181701772 292834202 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0464Value
def ProductNode0465 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0464
theorem ProductNode0465Value : ProductNode0465 = (word 1502906401 158673832 1181701772 292834202 0 0 0 0) := by
  unfold ProductNode0465
  rw [ProductNode0464Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0465Value
def ProductNode0466 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0465
theorem ProductNode0466Value : ProductNode0466 = (word 1502906401 158673832 1181701772 292834202 0 0 0 0) := by
  unfold ProductNode0466
  rw [ProductNode0465Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0466Value
def ProductNode0467 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0466
theorem ProductNode0467Value : ProductNode0467 = (word 1502906401 158673832 1181701772 292834202 0 0 0 0) := by
  unfold ProductNode0467
  rw [ProductNode0466Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0467Value
def ProductNode0468 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0467
theorem ProductNode0468Value : ProductNode0468 = (word 1502906401 158673832 1181701772 292834202 0 0 0 0) := by
  unfold ProductNode0468
  rw [ProductNode0467Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0468Value
def ProductNode0469 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0468
theorem ProductNode0469Value : ProductNode0469 = (word 1502906401 158673832 1181701772 292834202 0 0 0 0) := by
  unfold ProductNode0469
  rw [ProductNode0468Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0469Value
def ProductNode0470 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0469
theorem ProductNode0470Value : ProductNode0470 = (word 1502906401 158673832 1181701772 292834202 0 0 0 0) := by
  unfold ProductNode0470
  rw [ProductNode0469Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0470Value
def ProductNode0471 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0470
theorem ProductNode0471Value : ProductNode0471 = (word 1502906401 158673832 1181701772 292834202 0 0 0 0) := by
  unfold ProductNode0471
  rw [ProductNode0470Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0471Value
def ProductNode0472 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0471
theorem ProductNode0472Value : ProductNode0472 = (word 1502906401 158673832 1181701772 292834202 0 0 0 0) := by
  unfold ProductNode0472
  rw [ProductNode0471Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0472Value
def ProductNode0473 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0472
theorem ProductNode0473Value : ProductNode0473 = (word 1502906401 158673832 1181701772 292834202 0 0 0 0) := by
  unfold ProductNode0473
  rw [ProductNode0472Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0473Value
def ProductNode0474 : WideExact := ProductNode0045 + ProductNode0473
theorem ProductNode0474Value : ProductNode0474 = (word 21454009 1863351783 565218129 1724639733 0 0 0 0) := by
  unfold ProductNode0474
  rw [ProductNode0045Value,ProductNode0473Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 666031255 1704677951 1531000004 1431805531 0 0 0 0 1 0 0 0 0 0 0 0 1502906401 158673832 1181701772 292834202 0 0 0 0 21454009 1863351783 565218129 1724639733 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0474Value
def ProductNode0475 : WideExact := ProductNode0043 + ProductNode0474
theorem ProductNode0475Value : ProductNode0475 = (word 794975643 1572972459 1601660774 2035948322 0 0 0 0) := by
  unfold ProductNode0475
  rw [ProductNode0043Value,ProductNode0474Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 773521634 1857104323 1036442645 311308589 0 0 0 0 1 0 0 0 0 0 0 0 21454009 1863351783 565218129 1724639733 0 0 0 0 794975643 1572972459 1601660774 2035948322 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0475Value
def ProductNode0476 : WideExact := ProductNode0042 + ProductNode0475
theorem ProductNode0476Value : ProductNode0476 = (word 1056806701 143501844 797562247 1299531117 0 0 0 0) := by
  unfold ProductNode0476
  rw [ProductNode0042Value,ProductNode0475Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 261831058 718013032 1343385120 1411066442 0 0 0 0 1 0 0 0 0 0 0 0 794975643 1572972459 1601660774 2035948322 0 0 0 0 1056806701 143501844 797562247 1299531117 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0476Value
def ProductNode0477 : WideExact := ProductNode0037 + ProductNode0476
theorem ProductNode0477Value : ProductNode0477 = (word 921303512 1200404579 1135937009 1654381700 0 0 0 0) := by
  unfold ProductNode0477
  rw [ProductNode0037Value,ProductNode0476Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 2011980458 1056902735 338374762 354850583 0 0 0 0 1 0 0 0 0 0 0 0 1056806701 143501844 797562247 1299531117 0 0 0 0 921303512 1200404579 1135937009 1654381700 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0477Value
def ProductNode0478 : WideExact := ProductNode0036 + ProductNode0477
theorem ProductNode0478Value : ProductNode0478 = (word 830089244 553365279 1087460937 897105056 0 0 0 0) := by
  unfold ProductNode0478
  rw [ProductNode0036Value,ProductNode0477Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 2056269379 1500444347 2099007575 1390207003 0 0 0 0 1 0 0 0 0 0 0 0 921303512 1200404579 1135937009 1654381700 0 0 0 0 830089244 553365279 1087460937 897105056 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0478Value
def ProductNode0479 : WideExact := ProductNode0034 + ProductNode0478
theorem ProductNode0479Value : ProductNode0479 = (word 168139792 2094949471 400416424 1388380921 0 0 0 0) := by
  unfold ProductNode0479
  rw [ProductNode0034Value,ProductNode0478Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1485534195 1541584192 1460439134 491275865 0 0 0 0 1 0 0 0 0 0 0 0 830089244 553365279 1087460937 897105056 0 0 0 0 168139792 2094949471 400416424 1388380921 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0479Value
def ProductNode0480 : WideExact := ProductNode0033 + ProductNode0479
theorem ProductNode0480Value : ProductNode0480 = (word 1629260279 1297821435 282232792 2038337383 0 0 0 0) := by
  unfold ProductNode0480
  rw [ProductNode0033Value,ProductNode0479Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 1461120487 1350355611 2029300015 649956462 0 0 0 0 1 0 0 0 0 0 0 0 168139792 2094949471 400416424 1388380921 0 0 0 0 1629260279 1297821435 282232792 2038337383 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0480Value
def ProductNode0481 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0480
theorem ProductNode0481Value : ProductNode0481 = (word 1629260279 1297821435 282232792 2038337383 0 0 0 0) := by
  unfold ProductNode0481
  rw [ProductNode0480Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0481Value
def ProductNode0482 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0481
theorem ProductNode0482Value : ProductNode0482 = (word 1629260279 1297821435 282232792 2038337383 0 0 0 0) := by
  unfold ProductNode0482
  rw [ProductNode0481Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0482Value
def ProductNode0483 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0482
theorem ProductNode0483Value : ProductNode0483 = (word 1629260279 1297821435 282232792 2038337383 0 0 0 0) := by
  unfold ProductNode0483
  rw [ProductNode0482Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0483Value
def ProductNode0484 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0483
theorem ProductNode0484Value : ProductNode0484 = (word 1629260279 1297821435 282232792 2038337383 0 0 0 0) := by
  unfold ProductNode0484
  rw [ProductNode0483Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0484Value
def ProductNode0485 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0484
theorem ProductNode0485Value : ProductNode0485 = (word 1629260279 1297821435 282232792 2038337383 0 0 0 0) := by
  unfold ProductNode0485
  rw [ProductNode0484Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0485Value
def ProductNode0486 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0485
theorem ProductNode0486Value : ProductNode0486 = (word 1629260279 1297821435 282232792 2038337383 0 0 0 0) := by
  unfold ProductNode0486
  rw [ProductNode0485Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0486Value
def ProductNode0487 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0486
theorem ProductNode0487Value : ProductNode0487 = (word 1629260279 1297821435 282232792 2038337383 0 0 0 0) := by
  unfold ProductNode0487
  rw [ProductNode0486Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0487Value
def ProductNode0488 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0487
theorem ProductNode0488Value : ProductNode0488 = (word 1629260279 1297821435 282232792 2038337383 0 0 0 0) := by
  unfold ProductNode0488
  rw [ProductNode0487Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0488Value
def ProductNode0489 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0488
theorem ProductNode0489Value : ProductNode0489 = (word 1629260279 1297821435 282232792 2038337383 0 0 0 0) := by
  unfold ProductNode0489
  rw [ProductNode0488Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0489Value
def ProductNode0490 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0489
theorem ProductNode0490Value : ProductNode0490 = (word 1629260279 1297821435 282232792 2038337383 0 0 0 0) := by
  unfold ProductNode0490
  rw [ProductNode0489Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0490Value
def ProductNode0491 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0490
theorem ProductNode0491Value : ProductNode0491 = (word 1629260279 1297821435 282232792 2038337383 0 0 0 0) := by
  unfold ProductNode0491
  rw [ProductNode0490Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0491Value
def ProductNode0492 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0491
theorem ProductNode0492Value : ProductNode0492 = (word 1629260279 1297821435 282232792 2038337383 0 0 0 0) := by
  unfold ProductNode0492
  rw [ProductNode0491Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0492Value
def ProductNode0493 : WideExact := ProductNode0100 + ProductNode0147
theorem ProductNode0493Value : ProductNode0493 = (word 417397639 1186937833 2107241631 665487904 0 0 0 0) := by
  unfold ProductNode0493
  rw [ProductNode0100Value,ProductNode0147Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_right _
#print axioms ProductNode0493Value
def ProductNode0494 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0493
theorem ProductNode0494Value : ProductNode0494 = (word 417397639 1186937833 2107241631 665487904 0 0 0 0) := by
  unfold ProductNode0494
  rw [ProductNode0493Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0494Value
def ProductNode0495 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0494
theorem ProductNode0495Value : ProductNode0495 = (word 417397639 1186937833 2107241631 665487904 0 0 0 0) := by
  unfold ProductNode0495
  rw [ProductNode0494Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0495Value
def ProductNode0496 : WideExact := ProductNode0096 + ProductNode0495
theorem ProductNode0496Value : ProductNode0496 = (word 1334678286 346989759 1084797738 628755475 0 0 0 0) := by
  unfold ProductNode0496
  rw [ProductNode0096Value,ProductNode0495Value]
  exact by
    simpa only [show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl,one_mul] using (first_muladd_remainders 917280647 1307535573 1125039754 2110751218 0 0 0 0 1 0 0 0 0 0 0 0 417397639 1186937833 2107241631 665487904 0 0 0 0 1334678286 346989759 1084797738 628755475 0 0 0 0
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl)
    (by rfl))
#print axioms ProductNode0496Value
def ProductNode0497 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0496
theorem ProductNode0497Value : ProductNode0497 = (word 1334678286 346989759 1084797738 628755475 0 0 0 0) := by
  unfold ProductNode0497
  rw [ProductNode0496Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0497Value
def ProductNode0498 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0497
theorem ProductNode0498Value : ProductNode0498 = (word 1334678286 346989759 1084797738 628755475 0 0 0 0) := by
  unfold ProductNode0498
  rw [ProductNode0497Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0498Value
def ProductNode0499 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0498
theorem ProductNode0499Value : ProductNode0499 = (word 1334678286 346989759 1084797738 628755475 0 0 0 0) := by
  unfold ProductNode0499
  rw [ProductNode0498Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0499Value
def ProductNode0500 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0499
theorem ProductNode0500Value : ProductNode0500 = (word 1334678286 346989759 1084797738 628755475 0 0 0 0) := by
  unfold ProductNode0500
  rw [ProductNode0499Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0500Value
def ProductNode0501 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0500
theorem ProductNode0501Value : ProductNode0501 = (word 1334678286 346989759 1084797738 628755475 0 0 0 0) := by
  unfold ProductNode0501
  rw [ProductNode0500Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0501Value
def ProductNode0502 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0501
theorem ProductNode0502Value : ProductNode0502 = (word 1334678286 346989759 1084797738 628755475 0 0 0 0) := by
  unfold ProductNode0502
  rw [ProductNode0501Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0502Value
def ProductNode0503 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0502
theorem ProductNode0503Value : ProductNode0503 = (word 1334678286 346989759 1084797738 628755475 0 0 0 0) := by
  unfold ProductNode0503
  rw [ProductNode0502Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0503Value
def ProductNode0504 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0503
theorem ProductNode0504Value : ProductNode0504 = (word 1334678286 346989759 1084797738 628755475 0 0 0 0) := by
  unfold ProductNode0504
  rw [ProductNode0503Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0504Value
def ProductNode0505 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0504
theorem ProductNode0505Value : ProductNode0505 = (word 1334678286 346989759 1084797738 628755475 0 0 0 0) := by
  unfold ProductNode0505
  rw [ProductNode0504Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0505Value
def ProductNode0506 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0505
theorem ProductNode0506Value : ProductNode0506 = (word 1334678286 346989759 1084797738 628755475 0 0 0 0) := by
  unfold ProductNode0506
  rw [ProductNode0505Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0506Value
def ProductNode0507 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0506
theorem ProductNode0507Value : ProductNode0507 = (word 1334678286 346989759 1084797738 628755475 0 0 0 0) := by
  unfold ProductNode0507
  rw [ProductNode0506Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0507Value
def ProductNode0508 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0507
theorem ProductNode0508Value : ProductNode0508 = (word 1334678286 346989759 1084797738 628755475 0 0 0 0) := by
  unfold ProductNode0508
  rw [ProductNode0507Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0508Value
def ProductNode0509 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0508
theorem ProductNode0509Value : ProductNode0509 = (word 1334678286 346989759 1084797738 628755475 0 0 0 0) := by
  unfold ProductNode0509
  rw [ProductNode0508Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0509Value
def ProductNode0510 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0509
theorem ProductNode0510Value : ProductNode0510 = (word 1334678286 346989759 1084797738 628755475 0 0 0 0) := by
  unfold ProductNode0510
  rw [ProductNode0509Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0510Value
def ProductNode0511 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0510
theorem ProductNode0511Value : ProductNode0511 = (word 1334678286 346989759 1084797738 628755475 0 0 0 0) := by
  unfold ProductNode0511
  rw [ProductNode0510Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0511Value
def ProductNode0512 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0511
theorem ProductNode0512Value : ProductNode0512 = (word 1334678286 346989759 1084797738 628755475 0 0 0 0) := by
  unfold ProductNode0512
  rw [ProductNode0511Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0512Value
def ProductNode0513 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0512
theorem ProductNode0513Value : ProductNode0513 = (word 1334678286 346989759 1084797738 628755475 0 0 0 0) := by
  unfold ProductNode0513
  rw [ProductNode0512Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0513Value
def ProductNode0514 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0513
theorem ProductNode0514Value : ProductNode0514 = (word 1334678286 346989759 1084797738 628755475 0 0 0 0) := by
  unfold ProductNode0514
  rw [ProductNode0513Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0514Value
def ProductNode0515 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0514
theorem ProductNode0515Value : ProductNode0515 = (word 1334678286 346989759 1084797738 628755475 0 0 0 0) := by
  unfold ProductNode0515
  rw [ProductNode0514Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0515Value
def ProductNode0516 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0515
theorem ProductNode0516Value : ProductNode0516 = (word 1334678286 346989759 1084797738 628755475 0 0 0 0) := by
  unfold ProductNode0516
  rw [ProductNode0515Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0516Value
def ProductNode0517 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0516
theorem ProductNode0517Value : ProductNode0517 = (word 1334678286 346989759 1084797738 628755475 0 0 0 0) := by
  unfold ProductNode0517
  rw [ProductNode0516Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0517Value
def ProductNode0518 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0517
theorem ProductNode0518Value : ProductNode0518 = (word 1334678286 346989759 1084797738 628755475 0 0 0 0) := by
  unfold ProductNode0518
  rw [ProductNode0517Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0518Value
def ProductNode0519 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0518
theorem ProductNode0519Value : ProductNode0519 = (word 1334678286 346989759 1084797738 628755475 0 0 0 0) := by
  unfold ProductNode0519
  rw [ProductNode0518Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0519Value
def ProductNode0520 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0519
theorem ProductNode0520Value : ProductNode0520 = (word 1334678286 346989759 1084797738 628755475 0 0 0 0) := by
  unfold ProductNode0520
  rw [ProductNode0519Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0520Value
def ProductNode0521 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0520
theorem ProductNode0521Value : ProductNode0521 = (word 1334678286 346989759 1084797738 628755475 0 0 0 0) := by
  unfold ProductNode0521
  rw [ProductNode0520Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0521Value
def ProductNode0522 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0521
theorem ProductNode0522Value : ProductNode0522 = (word 1334678286 346989759 1084797738 628755475 0 0 0 0) := by
  unfold ProductNode0522
  rw [ProductNode0521Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0522Value
def ProductNode0523 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0522
theorem ProductNode0523Value : ProductNode0523 = (word 1334678286 346989759 1084797738 628755475 0 0 0 0) := by
  unfold ProductNode0523
  rw [ProductNode0522Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0523Value
def ProductNode0524 : WideExact := (word 0 0 0 0 0 0 0 0) + ProductNode0523
theorem ProductNode0524Value : ProductNode0524 = (word 1334678286 346989759 1084797738 628755475 0 0 0 0) := by
  unfold ProductNode0524
  rw [ProductNode0523Value]
  simp only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl, show (word 1 0 0 0 0 0 0 0) = (1:WideExact) from rfl]
  exact product_zero_left _
#print axioms ProductNode0524Value
end AspisRefine.PinnedArithmetic
